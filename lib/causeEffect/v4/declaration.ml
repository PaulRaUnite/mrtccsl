
open Ppx_compare_lib.Builtin
open Ppx_sexp_conv_lib.Conv

(** Communication pattern. *)
type 'e comm_pattern =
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

(** Functional chain extraction declaration. *)
type 'event t =
  | Declaration of
      { communication : 'event comm_pattern list
      ; chains : (string * 'event FC.sem_variation) list
      }
[@@deriving compare, sexp]
