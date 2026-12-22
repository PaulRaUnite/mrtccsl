(** Dependency tree and their operations. *)

open Common
open Prelude

(** Type of the dependency trees, which is a witness of event dependencies in time. *)
type ('event, 'time) t =
  | Uninit
  (** Uninit variant represents dependency that cannot be traced to external source. *)
  | Dependency of
      { event : 'event
      ; time : 'time
      ; transitive : ('event, 'time) t list
      }
  (** Dependency records external instant and its dependencies. A leaf is a source instant, and is identified by empty [transitive] list. *)

(** Check if the tree contain no uninitialized *)
let rec is_valid = function
  | Uninit -> false
  | Dependency { transitive; _ } -> List.for_all is_valid transitive
;;
