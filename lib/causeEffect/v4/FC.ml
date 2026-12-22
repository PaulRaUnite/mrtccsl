(** Functional chains and response time. *)

open Common
open Prelude
open Ppx_compare_lib.Builtin

(** Type of functional chain specifications. *)
type 'event chain = Chain of 'event list [@@deriving compare]

(** Functional chain instance. Not empty. *)
type ('event, 'time) instance = Instance of ('event * 'time) array

let instance_start (Instance instants) = Array.get instants 0

let instance_end (Instance instants) =
  Array.get instants (Int.pred @@ Array.length instants)
;;

(** Functional chain instance with response instant identified. *)
type ('event, 'time) instance_resp = ('event, 'time) instance * response:('event * 'time)

(** Functional chain instance with stimulus instant identified. *)
type ('event, 'time) instance_resp_stim =
  stimulus:('event * 'time) * ('event, 'time) instance * response:('event * 'time)

(** Stimulus variation specifies which worst case of cause appearence is meant. *)
type stimulus_sem =
  | ReducedInterval
  (** Readuced interval considers first event of the chain to destructively acquire the stimulus. *)
  | FullInterval
  (** Full interval considers that the stimulus can appear in between reactions. *)
  | Immediate
  (** Immediate semantics assumes that the FC considers the current environment as its reaction stimulus. *)
[@@deriving compare]

(** Response variation specifies which chain should be chosen out for a given stimulus of equivalent, or extended, or not filtered out at all. *)
type response_sem =
  | Reaction (** Reaction time specifies the minimum response time to a stimulus. *)
  | DataAge (** Data age specifies the maximum response time to a stimulus. *)
  | ResponseAge (** Response age extends data age until the reaction is overwritten. *)
  | Plain
  (** Plain specifies that no selection should be made producing average response time. *)
[@@deriving compare]

(** Validity semantic variation : only FC event-related data need to be externally derived, or all inputs. *)
type validity_sem =
  | FCOnly (** Only FC event-related operations data need to be externally derived. *)
  | AllInputs
  (** All inputs' data to all involved operations need to be externally derived. *)
[@@deriving compare]

(** Semantic variations of functional chains. *)
type 'event sem_variation =
  | SemVariation of
      { stimulus : stimulus_sem
      ; chain : 'event chain
      ; response : response_sem
      ; validity : validity_sem
      }
[@@deriving compare]

type 'event declaration =
  | Declaration of
      { communication : 'event Comm.Pattern.t list
      ; chains : (name:string * 'event sem_variation) list
      }

module type Event = sig
  include Interface.TotalOrder
  include Interface.Stringable with type t := t
end

module type Time = sig
  include Interface.TotalOrder
  include Interface.Stringable with type t := t
  include Interface.Number.Ring with type t := t
end

module Semantics (E : Event) (T : Time) = struct
  open Runtime

  module Instant = struct
    type t = E.t * T.t [@@deriving compare]
  end

  module Key = struct
    module Trace = struct
      type t = TraceInput [@@deriving compare]
    end

    module FC = struct
      type t = E.t chain [@@deriving compare]
    end

    module FCValid = struct
      type t = FC.t * validity_sem [@@deriving compare]
    end

    module FCValidRespSem = struct
      type t = FCValid.t * response_sem [@@deriving compare]
    end

    module FCValidRespStimSem = struct
      type t = FCValidRespSem.t * stimulus_sem [@@deriving compare]
    end
  end

  module Index = struct
    module Trace = struct
      type key = Key.Trace.t
      type 'v t = One of 'v

      let map f (One v) = One (f v)
      let gather xs = One (List.map (fun (One x) -> x) xs)
      let find_opt Key.Trace.TraceInput (One x) = Some x
      let singleton Key.Trace.TraceInput x = One x
    end

    module Generic (K : Map.OrderedType) = struct
      include Map.Make (K)

      let gather list =
        List.fold_left
          (merge (fun _ acc x ->
             match acc, x with
             | Some acc, Some x -> Some (x :: acc)
             | Some acc, None -> Some acc
             | None, Some x -> Some [ x ]
             | None, None -> None))
          empty
          list
      ;;
    end

    module Never = struct
      type key = |
      type 'v t = unit

      let map _ () = ()
      let gather _ = ()
      let find_opt _ _ = None
      let singleton _ _ = ()
    end

    module FC = Generic (E)
    module FCValid = Generic (Key.FCValid)
    module FCValidRespSem = Generic (Key.FCValidRespSem)
    module FCValidRespStimSem = Generic (Key.FCValidRespStimSem)
  end

  module EventMap = Map.Make (E)
  module QueueName = Comm.Pattern.QueueName.Make (E)
  module CommCompiled = Comm.Compiled (E) (QueueName)

  (** Layers. *)
  module L = struct
    (** Event layer. *)
    module C = struct
      include Task (Index.Trace) (Index.FC)

      let of_network net : _ layer =
        let net = ref net in
        let task listeners =
          fun (event, time) ->
          net
          := match CommCompiled.step !net event time with
             | Ok (output, new_net) ->
               Option.iter (listeners event) output;
               new_net
             | Error CommCompiled.(UnknownEvent (e, t)) ->
               failwithf "unknown event %s at time %s" (E.to_string e) (T.to_string t)
             | Error CommCompiled.(InvalidInputCondition ((e, t), _)) ->
               (* TODO: report state *)
               failwithf
                 "invalid state at instant (%s, %s)"
                 (E.to_string e)
                 (T.to_string t)
        in
        One task
      ;;
    end

    (** Validity layer. *)
    module V = Task (Index.FC) (Index.FCValid)

    (** Response layer. *)
    module R = Task (Index.FCValid) (Index.FCValidRespSem)

    (** Stimulus layer. *)
    module S = Task (Index.FCValidRespSem) (Index.FCValidRespStimSem)

    (** Response time computation layer. *)
    module T = struct
      module T = Task (Index.FCValidRespStimSem) (Index.FCValidRespStimSem)
      include T
      include SeqComp (T) (T) (T)
    end

    (** eXternal layer. *)
    module X = Task (Index.FCValidRespStimSem) (Index.Never)

    module TX = struct
      module Self = Task (Index.FCValidRespStimSem) (Index.Never)
      include Self
      include Runtime.SeqComp (T) (X) (Self)
    end

    module STX = struct
      module Self = Task (Index.FCValidRespSem) (Index.Never)
      include Self
      include Runtime.SeqComp (S) (TX) (Self)
    end

    module RSTX = struct
      module Self = Task (Index.FCValid) (Index.Never)
      include Self
      include Runtime.SeqComp (R) (STX) (Self)
    end

    module VRSTX = struct
      module Self = Task (Index.FC) (Index.Never)
      include Self
      include Runtime.SeqComp (V) (RSTX) (Self)
    end

    module CVRSTX = struct
      module Self = Task (Index.Trace) (Index.Never)
      include Self
      include Runtime.SeqComp (C) (VRSTX) (Self)
    end
  end

  let map (module Task : Runtime.TaskS) ~f in_id out_id
    : Task.out_id * ('a, 'b) Task.layer
    =
    let open Task in
    let task =
      fun listeners ->
      let out = listeners out_id in
      fun i ->
        let c = f i in
        out c
    in
    out_id, IM.singleton in_id task
  ;;

  let filter_map (module Task : Runtime.TaskS) ~f in_id out_id
    : Task.out_id * ('a, 'b) Task.layer
    =
    let open Task in
    let task =
      fun listeners ->
      let out = listeners out_id in
      fun i ->
        let c = f i in
        Option.iter out c
    in
    out_id, IM.singleton in_id task
  ;;

  let iter (module Task : Runtime.TaskS) ~f in_id : ('a, 'b) Task.layer =
    let open Task in
    let task = fun _ i -> f i in
    IM.singleton in_id task
  ;;

  module Valididity = struct
    (** Raised when a dependency tree contains several times when seeked out event occurs in the past. *)
    exception DependencyAmbiguity

    (** Select the instance of functional chain in the dependency tree following the chain events. *)
    let chain_valid_chain =
      let rec get_chain events tree =
        match events with
        | [] -> None
        | e :: subevents ->
          DepTree.(
            (match tree with
             | Uninit -> None
             | Dependency { event; time; transitive } ->
               (match E.compare event e with
                | 0 ->
                  let subchains = List.filter_map (get_chain subevents) transitive in
                  (match subchains with
                   | [] -> None
                   | [ subchain ] -> Some ((event, time) :: subchain)
                   (* WARNING: relation between the dependencies and events is such that at most one should be found in a tree, otherwise the choice is ambiguous. *)
                   | _ -> raise DependencyAmbiguity)
                | _ -> None)))
      in
      fun (Chain events) ->
        let events = List.rev events in
        fun tree ->
          let* instance = get_chain events tree in
          Some (Instance (Array.of_list (List.rev instance)))
    ;;

    (** Select the instance of functional chain in the dependency tree following the chain events, only when all consumed data is externally initialized. *)
    let data_valid_chain =
      let rec get_chain events tree : (_ option, unit) result =
        match events with
        | [] -> Ok None
        | e :: subevents ->
          let open DepTree in
          (match tree with
           | Uninit -> Error ()
           | Dependency { event; time; transitive } ->
             if E.compare event e = 0
             then (
               let subchains =
                 List.fold_leftr
                   (fun acc subtree ->
                      match get_chain subevents subtree with
                      | Ok (Some chain) -> Ok (chain :: acc)
                      | Ok None -> Ok acc
                      | Error () -> Error ())
                   []
                   transitive
               in
               match subchains with
               | Ok [] -> Ok None
               | Ok [ subchain ] -> Ok (Some ((event, time) :: subchain))
               (* WARNING: relation between the dependencies and events is such that at most one should be found in a tree, otherwise the choice is ambiguous. *)
               | Ok _ -> raise DependencyAmbiguity
               | Error () -> Error ())
             else Ok None)
      in
      fun (Chain events) ->
        let events = List.rev events in
        fun tree ->
          match get_chain events tree with
          | Ok (Some instance) -> Some (Instance (Array.of_list (List.rev instance)))
          | _ -> None
    ;;

    (** Returns a layer that computes fully data-valid functional chains. *)
    let full_valid (Chain events as chain) =
      let id = Option.unwrap ~expect:"chain cannot be empty" @@ List.last events in
      let out_id = chain, AllInputs in
      filter_map (module L.V) ~f:(data_valid_chain chain) id out_id
    ;;

    (** Returns a layer that computs a valid functional chain in the chain data. *)
    let chain_valid (Chain events as chain) =
      let id = Option.unwrap ~expect:"chain cannot be empty" @@ List.last events in
      let out_id = chain, FCOnly in
      filter_map (module L.V) ~f:(chain_valid_chain chain) id out_id
    ;;
  end

  module Response = struct
    (** Returns a layer that computes reaction time. *)
    let reaction id =
      let out_id = id, Reaction in
      let prev = ref None in
      let selector instance =
        let _, t = instance_start instance in
        match !prev with
        | Some p when T.compare p t = 0 -> None
        | _ ->
          prev := Some t;
          let response = instance_end instance in
          Some (instance, ~response)
      in
      filter_map (module L.R) ~f:selector id out_id
    ;;

    let[@inline always] age ~response_selector id out_id =
      let prev = ref None in
      let selector next_chain =
        let i = instance_start next_chain in
        let ir =
          match !prev with
          | Some (pi, last_chain) ->
            if Instant.compare pi i = 0
            then None
            else (
              let response = response_selector last_chain next_chain in
              Some (last_chain, ~response))
          | None -> None
        in
        prev := Some (i, next_chain);
        ir
      in
      filter_map (module L.R) ~f:selector id out_id
    ;;

    (** Returns a layer that computes data age and so returns the shortest chain out of equivalent. *)
    let data_age id =
      let out_id = id, DataAge in
      let response_selector last_chain _ = instance_end last_chain in
      age ~response_selector id out_id
    ;;

    (** Returns a layer that computes response age and so returns the longest chain out of equivalent. *)
    let response_age id =
      let out_id = id, ResponseAge in
      let response_selector _ next_chain = instance_end next_chain in
      age ~response_selector id out_id
    ;;

    (** Returns a layer that does not filter chain instances. *)
    let plain id =
      let out_id = id, Plain in
      let f (instance : (E.t, T.t) instance) =
        let response = instance_end instance in
        instance, ~response
      in
      map (module L.R) ~f id out_id
    ;;
  end

  module TSet = Set.Make (T)

  module Stimulus = struct
    (** Returns a layer that considers chain start as the stimulus occurrence. *)
    let immediate id =
      let out_id = id, Immediate in
      let f (Instance instants, ~response) : (E.t, T.t) instance_resp_stim =
        let stimulus = Array.get instants 0 in
        ~stimulus, Instance instants, ~response
      in
      map (module L.S) ~f id out_id
    ;;

    (** Returns layers that consider stimulus occurrence from the previous start instant. *)
    let reduced_interval (Chain chain) id =
      let out_id = id, ReducedInterval in
      let start_event = List.hd chain in
      let start_times = ref TSet.empty in
      let chain_mapper (instance, ~response) =
        if TSet.is_empty !start_times
        then None
        else (
          let _, t = instance_start instance in
          let prev, _, future = TSet.split t !start_times in
          let stimulus = TSet.max_elt_opt prev in
          let stimulus = Option.value ~default:t stimulus in
          start_times := TSet.add t future;
          Some (~stimulus:(start_event, stimulus), instance, ~response))
      and event_saver (e, t) =
        if E.compare e start_event = 0 then start_times := TSet.add t !start_times
      in
      ( filter_map (module L.S) ~f:chain_mapper id out_id
      , iter (module L.C) ~f:event_saver Key.Trace.TraceInput )
    ;;

    (** Returns a layer that considers stimulus to occur between the successful chains. *)
    let full_interval id =
      let out_id = id, FullInterval in
      let prev_chain = ref None in
      let chain_mapper (instance, ~response) =
        let i = instance_start instance in
        let sir =
          match !prev_chain with
          | Some prev -> Some (~stimulus:prev, instance, ~response)
          | None -> None
        in
        prev_chain := Some i;
        sir
      in
      filter_map (module L.S) ~f:chain_mapper id out_id
    ;;
  end

  let response_time_layer id =
    let f
          ((~stimulus:(_, start), _, ~response:(_, finish)) :
            (E.t, T.t) instance_resp_stim)
      : T.t
      =
      T.sub finish start
    in
    map (module L.T) ~f id id
  ;;

  let output_listener listen name id =
    let f = listen name id in
    iter (module L.X) ~f id
  ;;

  let of_decl (Declaration { communication; chains }) listen =
    let communication = List.sort_uniq (Comm.Pattern.compare E.compare) communication in
    let pattern_nets = List.map Comm.Pattern.make communication in
    let net = Comm.compose (module E) (module QueueName) pattern_nets in
    let net = CommCompiled.compile net in
    let comm = L.C.of_network net in
    let layers = ~c:[ comm ], ~v:[], ~r:[], ~s:[], ~t:[], ~l:[] in
    let ~c, ~v, ~r, ~s, ~t, ~l =
      List.fold_left
        (fun (~c, ~v, ~r, ~s, ~t, ~l)
          (~name, SemVariation { stimulus; response; chain; validity }) ->
           let id, new_v =
             match validity with
             | FCOnly -> Valididity.chain_valid chain
             | AllInputs -> Valididity.full_valid chain
           in
           let v = new_v :: v in
           let id, new_r =
             match response with
             | Reaction -> Response.reaction id
             | DataAge -> Response.data_age id
             | ResponseAge -> Response.response_age id
             | Plain -> Response.plain id
           in
           let r = new_r :: r in
           let id, s, c =
             match stimulus with
             | Immediate ->
               let id, new_s = Stimulus.immediate id in
               id, new_s :: s, c
             | FullInterval ->
               let id, new_s = Stimulus.full_interval id in
               id, new_s :: s, c
             | ReducedInterval ->
               let (id, new_s), new_c = Stimulus.reduced_interval chain id in
               id, new_s :: s, new_c :: c
           in
           let _, new_t = response_time_layer id in
           let t = new_t :: t in
           let l = output_listener listen name id :: l in
           ~c, ~v, ~r, ~s, ~t, ~l)
        layers
        chains
    in
    let c = L.C.par_comp c
    and v = L.V.par_unique_comp v
    and r = L.R.par_unique_comp r
    and s = L.S.par_unique_comp s
    and t = L.T.par_unique_comp t
    and l = L.X.par_comp l in
    let runtime =
      L.CVRSTX.compose
        c
        (L.VRSTX.compose v (L.RSTX.compose r (L.STX.compose s (L.TX.compose t l))))
    in
    L.CVRSTX.perform Key.Trace.TraceInput runtime (fun _ _ -> ())
  ;;
end
