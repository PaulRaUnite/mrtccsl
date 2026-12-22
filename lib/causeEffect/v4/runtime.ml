(** Execution driver (in a sense of driving something), essentially, an acyclically dependent task runtime. *)

module type Index = sig
  type key
  type 'v t

  val map : ('a -> 'b) -> 'a t -> 'b t
  val gather : 'v t list -> 'v list t
  val find_opt : key -> 'v t -> 'v option
  val singleton : key -> 'v -> 'v t
end

module type TaskS = sig
  module IM : Index

  type out_id

  (** A potentially stateful (effectful) computation that may output in a result. The recepients of the results are chosen from the index. Kind of like ['i -> 'o list]*)
  type ('i, 'o) t = 'o listeners -> 'i -> unit

  (** An index of functions that process some type ['i], identified by name [OM.key]. *)
  and 'o listeners = out_id -> 'o -> unit

  (** An index of executable blocks ['i -> 'o], identified by name [IM.key]. *)
  type ('i, 'o) layer = ('i, 'o) t IM.t

  val perform : IM.key -> ('i, 'o) layer -> 'o listeners -> 'i -> unit
end

(** Functor to sequentially compose the layers of the runtime. *)
module SeqComp
    (T1 : TaskS)
    (T2 : TaskS with type IM.key = T1.out_id)
    (T3 : TaskS with module IM = T1.IM and type out_id = T2.out_id) =
struct
  (** Composes layers sequentially together. *)
  let compose (source : ('a, 'b) T1.layer) (target : ('b, 'c) T2.layer)
    : ('a, 'c) T3.layer
    =
    let trans_apply task =
      fun c_listeners ->
      let a_listeners id = T2.perform id target c_listeners in
      task a_listeners
    in
    T1.IM.map trans_apply source
  ;;
end

module Task (IM : Index) (OM : Index) = struct
  module IM = IM

  type out_id = OM.key

  (** A potentially stateful (effectful) computation that may output in a result. The recepients of the results are chosen from the index. Kind of like ['i -> 'o list]*)
  type ('i, 'o) t = 'o listeners -> 'i -> unit

  and 'o listeners = out_id -> 'o -> unit

  type ('i, 'o) layer = ('i, 'o) t IM.t

  let perform id layer : ('i, 'o) t =
    match IM.find_opt id layer with
    | Some task -> task
    | None -> fun _ _ -> ()
  ;;

  (** Parallel composition of tasks. *)
  let par_comp (layers : _ layer list) : _ layer =
    let indices = List.map (fun ind -> ind) layers in
    let par_index =
      IM.map
        (fun tasks ->
           let block listeners =
             let procs = List.map (fun f -> f listeners) tasks in
             fun i -> List.iter (fun f -> f i) procs
           in
           block)
        (IM.gather indices)
    in
    par_index
  ;;

  (** Parallel composition of tasks. Their ID ([type key]) uniques identifies the computation. *)
  let par_unique_comp (layers : _ layer list) : _ layer =
    let indices = List.map (fun ind -> ind) layers in
    let par_index = IM.map (fun tasks -> List.hd tasks) (IM.gather indices) in
    par_index
  ;;
end
