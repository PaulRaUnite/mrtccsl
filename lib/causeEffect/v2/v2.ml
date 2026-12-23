module Declaration = Declaration

module Make (IDs : Impl.I) (Time : Signature.Time) = struct
  include Reaction.Make (Net.EventEqTransition) (IDs) (Time)
end
