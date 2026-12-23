
open Ppx_compare_lib.Builtin
open Ppx_sexp_conv_lib.Conv

(** Type of functional chain specifications. *)
type 'event chain = Chain of 'event list [@@deriving compare, sexp]

(** Stimulus variation specifies which worst case of cause appearence is meant. *)
type stimulus_sem =
  | ReducedInterval
  (** Readuced interval considers first event of the chain to destructively acquire the stimulus. *)
  | FullInterval
  (** Full interval considers that the stimulus can appear in between reactions. *)
  | Immediate
  (** Immediate semantics assumes that the FC considers the current environment as its reaction stimulus. *)
[@@deriving compare, sexp]

(** Response variation specifies which chain should be chosen out for a given stimulus of equivalent, or extended, or not filtered out at all. *)
type response_sem =
  | Reaction (** Reaction time specifies the minimum response time to a stimulus. *)
  | DataAge (** Data age specifies the maximum response time to a stimulus. *)
  | ResponseAge (** Response age extends data age until the reaction is overwritten. *)
  | Plain
  (** Plain specifies that no selection should be made producing average response time. *)
[@@deriving compare, sexp]

(** Validity semantic variation : only FC event-related data need to be externally derived, or all inputs. *)
type validity_sem =
  | FCOnly (** Only FC event-related operations data need to be externally derived. *)
  | AllInputs
  (** All inputs' data to all involved operations need to be externally derived. *)
[@@deriving compare, sexp]

(** Semantic variations of functional chains. *)
type 'event sem_variation =
  | SemVariation of
      { stimulus : stimulus_sem
      ; chain : 'event chain
      ; response : response_sem
      ; validity : validity_sem
      }
[@@deriving compare, sexp]
