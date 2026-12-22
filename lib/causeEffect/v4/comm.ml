(** Communication network definitions and its semantics. *)

open Common
open Prelude
open Ppx_compare_lib.Builtin

(** Arc weight. *)
type weight =
  | Sequentially of int
  | All
[@@deriving compare]

(** Arc semantics : copy or delete. *)
type arc_semantics =
  | Copy
  | Delete of weight
[@@deriving compare]

(** Input arc of transition. *)
type 'queue arc =
  | Arc of
      { source : 'queue
      ; sem : arc_semantics
      }
[@@deriving map, compare]

(** Transition in a communication network, indicates data dependencies and production related to some ['event]. *)
type ('event, 'queue) transition =
  | Transition of
      { event : 'event
      ; inputs : 'queue arc array
      ; outputs : 'queue array
      }
[@@deriving map, compare]

(** Location declaration, can indicate initial number of uninitialized tokens. *)
type 'queue location =
  | Location of
      { place : 'queue
      ; init_size : int
      }
[@@deriving map, compare]

(** Communication network declaration. *)
type ('event, 'queue) network =
  | Network of
      { transitions : ('event, 'queue) transition list
      ; locations : 'queue location list
      }

(** Communication patterns as communication network. *)
module Pattern = struct
  module QueueName = struct
    type 'e t =
      | QName of
          { writers : 'e list
          ; readers : 'e list
          ; init_size : int
          }
    [@@deriving compare]

    module Make (E : Interface.TotalOrder) = struct
      type nonrec t = E.t t

      let compare = compare E.compare
    end
  end

  open Ppx_sexp_conv_lib.Conv

  type 'e t =
    | Variable of
        { writers : 'e list
        ; readers : 'e list
        }
    | FIFO of
        { writers : 'e list
        ; readers : 'e list
        ; reset : 'e option
        }
  [@@deriving compare, sexp]

  (** [make_variable write read] returns a definition of a shared variable for [write] and [read] events. *)
  let make_variable ~writers ~readers : ('e, 'e QueueName.t) network =
    let queue = QueueName.QName { writers; readers; init_size = 1 } in
    let write_transitions =
      List.map
        (fun write ->
           Transition
             { event = write
             ; inputs = [| Arc { source = queue; sem = Delete (Sequentially 1) } |]
             ; outputs = [| queue |]
             })
        writers
    and read_transitions =
      List.map
        (fun read ->
           Transition
             { event = read
             ; inputs = [| Arc { source = queue; sem = Copy } |]
             ; outputs = [||]
             })
        readers
    in
    let transitions = List.append write_transitions read_transitions in
    let locations = [ Location { place = queue; init_size = 1 } ] in
    Network { transitions; locations }
  ;;

  (** [make_fifo ~write ~read ~reset] returns a definition of a FIFO queue for [write] and [read] events that can be reset/cleared on [reset] event if provided. *)
  let make_fifo ~writers ~readers ~reset : ('e, 'e QueueName.t) network =
    let queue =
      match reset with
      | Some reset ->
        QueueName.QName { writers = reset :: writers; readers; init_size = 0 }
      | None -> QueueName.QName { writers; readers; init_size = 0 }
    in
    let write_transitions =
      List.map
        (fun write -> Transition { event = write; inputs = [||]; outputs = [| queue |] })
        writers
    and read_transitions =
      List.map
        (fun read ->
           Transition
             { event = read
             ; inputs =
                 [| Arc { source = queue; sem = Copy }
                  ; Arc { source = queue; sem = Delete (Sequentially 1) }
                 |]
             ; outputs = [||]
             })
        readers
    in
    let transitions = List.append write_transitions read_transitions in
    let transitions =
      match reset with
      | Some reset ->
        Transition
          { event = reset
          ; inputs = [| Arc { source = queue; sem = Delete All } |]
          ; outputs = [||]
          }
        :: transitions
      | None -> transitions
    in
    let locations = [ Location { place = queue; init_size = 0 } ] in
    Network { transitions; locations }
  ;;

  (** [make pattern] constructs a network that encodes the pattern. *)
  let make = function
    | Variable { writers; readers } -> make_variable ~writers ~readers
    | FIFO { writers; readers; reset } -> make_fifo ~writers ~readers ~reset
  ;;
end

(** Raised when queues with the same name are declared to have different [init_size]. *)
exception QueueDefinitionConflict

(** Compose communication networks as union. *)
let compose (module E : Interface.TotalOrder) (module Q : Interface.TotalOrder) nets
  : (E.t, Q.t) network
  =
  let module MapE = Map.Make (E) in
  let module MapQ = Map.Make (Q) in
  let merge_transitions
        (Transition { event; inputs = i1; outputs = o1 })
        (Transition { event = _; inputs = i2; outputs = o2 })
    =
    let inputs = Array.append i1 i2
    and outputs = Array.append o1 o2 in
    Transition { event; inputs; outputs }
  in
  let merge_locations
        (Location { init_size = size1; _ } as l1)
        (Location { init_size = size2; _ })
    =
    if Int.equal size1 size2 then l1 else raise QueueDefinitionConflict
  in
  let populate (module M : Map.S) ~id ~merge acc values =
    List.fold_left
      (fun acc v ->
         let id = id v in
         let v =
           match M.find_opt id acc with
           | None -> v
           | Some prev -> merge prev v
         in
         M.add id v acc)
      acc
      values
  in
  let populate_transitions acc transitions =
    populate
      (module MapE)
      ~merge:merge_transitions
      ~id:(fun (Transition { event; _ }) -> event)
      acc
      transitions
  in
  let populate_locations acc locations =
    populate
      (module MapQ)
      ~merge:merge_locations
      ~id:(fun (Location { place; _ }) -> place)
      acc
      locations
  in
  let transitions, locations =
    List.split_map
      (fun (Network { transitions; locations }) -> transitions, locations)
      nets
  in
  let transitions = populate_transitions MapE.empty @@ List.concat transitions
  and locations = populate_locations MapQ.empty @@ List.concat locations in
  let unpack (module M : Map.S) m = List.map snd (M.to_list m) in
  Network
    { transitions = unpack (module MapE) transitions
    ; locations = unpack (module MapQ) locations
    }
;;

(** Native-queue version of communication network semantics. *)
module Compiled (E : Interface.TotalOrder) (Q : Interface.TotalOrder) = struct
  module Queue = struct
    type 'v t = Queue of Q.t * 'v Queue.t

    let make (Location { place; init_size }) =
      let q = Queue.create () in
      Queue.add_seq q (Seq.take init_size (Seq.repeat DepTree.Uninit));
      Queue (place, q)
    ;;

    let name (Queue (name, _)) = name [@@inline always]
    let repr (Queue (_, q)) = q
    let length q = Queue.length (repr q)
    let add v q = Queue.add v (repr q)
    let clear q = Queue.clear (repr q)

    let dropn n q =
      for _ = 0 to Int.pred n do
        Queue.drop (repr q)
      done
    ;;

    let peek q = Queue.peek (repr q)
  end

  module EventMap = Map.Make (E)

  type pointer = Pointer of int

  let get locs (Pointer i) = Array.get locs i
  let set locs (Pointer i) v = Array.set locs i v

  (** Network with queues *)
  type 'time network =
    | CompiledNetwork of
        { index : (E.t, pointer) transition EventMap.t
        ; locations : (E.t, 'time) DepTree.t Queue.t array
        }

  module QueueMap = Map.Make (Q)

  (** Convert declaration into an efficient executable network that extracts the functional chains. *)
  let compile (Network { transitions; locations }) =
    let locations = Array.of_list @@ List.map Queue.make locations in
    let queue_index =
      Array.fold_lefti
        (fun acc i q -> QueueMap.add (Queue.name q) (Pointer i) acc)
        QueueMap.empty
        locations
    in
    let map_queue q = QueueMap.find q queue_index in
    let index =
      List.fold_left
        (fun acc (Transition { event; _ } as t) ->
           let t = map_transition Fun.id map_queue t in
           EventMap.add event t acc)
        EventMap.empty
        transitions
    in
    CompiledNetwork { index; locations }
  ;;

  type advance_check_error = CheckFailedAt of pointer

  (** Check if transition can be safely fired : no queue reads non-existent data or deletes more than present. *)
  let can_advance locations inputs =
    let lenghts = Array.map (fun q -> Queue.length q) locations in
    let i =
      Array.find_index
        (fun (Arc { source; sem }) ->
           let correct =
             let prev = get lenghts source in
             match sem with
             | Copy -> prev >= 1
             | Delete weight ->
               let now =
                 match weight with
                 | All -> Int.min prev 0
                 | Sequentially w -> Int.sub prev w
               in
               set lenghts source now;
               now >= 0
           in
           not correct)
        inputs
    in
    match i with
    | Some i -> Error (Pointer i)
    | None -> Ok ()
  ;;

  (** Collect inputs of a transition. *)
  let collect_inputs locations inputs =
    Array.fold_left
      (fun acc (Arc { source; sem }) ->
         let q = get locations source in
         match sem with
         | Copy -> Queue.peek q :: acc
         | Delete (Sequentially w) ->
           Queue.dropn w q;
           acc
         | Delete All ->
           Queue.clear q;
           acc)
      []
      inputs
  ;;

  (** Add the token to the transition's output queues. *)
  let mutate_outputs locations outputs token =
    Array.iter
      (fun p ->
         let q = get locations p in
         Queue.add token q;
         set locations p q)
      outputs
  ;;

  type 'time instant = E.t * 'time

  (** Successful result of communication network step. *)
  type 'time step_ok = (E.t, 'time) DepTree.t option * 'time network

  (** Type of errors that can occur during execution of the communication network. *)
  type 'time step_error =
    | UnknownEvent of 'time instant
    (** Unknown event was received and strict advancement mode is set. *)
    | InvalidInputCondition of 'time instant * Q.t
    (** Input conditions are not satisfied : the queue does not have enough elements to copy or to delete. *)

  (** Advance the state of the communication network using the provided instant. *)
  let step ?(strict = false) (CompiledNetwork { index; locations } as cn) event time
    : ('time step_ok, 'time step_error) result
    =
    match EventMap.find_opt event index with
    | Some (Transition { inputs; outputs; _ }) ->
      (match can_advance locations inputs with
       | Ok () ->
         let input_trees = collect_inputs locations inputs in
         let token = DepTree.Dependency { event; time; transitive = input_trees } in
         mutate_outputs locations outputs token;
         Ok (Some token, CompiledNetwork { index; locations })
       | Error p ->
         Error (InvalidInputCondition ((event, time), Queue.name (get locations p))))
    | None -> if strict then Error (UnknownEvent (event, time)) else Ok (None, cn)
  ;;
end
