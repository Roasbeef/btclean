import BtcLean.Impl.ISA.PushFailure

/-!
  # Two-word barriers in the linked Next functions

  Both Go builds have two pointer writes for each successful push.
  The three malformed-push paths write the data word of an error
  interface after boxing the error.
-/

namespace BtcLean.Impl.ISA.Tokenizer

/-- The pointer update that triggers a two-word reservation. -/
inductive PointerUpdate where
  /-- Publish the record of a direct push. -/
  | directOpcode
  /-- Publish the data of a direct push. -/
  | directData
  /-- Publish the record after a length prefix. -/
  | prefixOpcode
  /-- Publish the data after a length prefix. -/
  | prefixData
  /-- Publish the error object for an invalid push. -/
  | failure (why : PushFailure)

end BtcLean.Impl.ISA.Tokenizer
