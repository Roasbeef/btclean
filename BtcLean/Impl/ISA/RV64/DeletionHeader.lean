import BtcLean.Impl.ISA.RV64.DeletionNext

/-!
  # The saved output header of the RV64 removal loop

  The loop keeps the length, the capacity and the pointer of its output in the
  frame across its calls.
-/

namespace BtcLean.Impl.ISA.RV64.Deletion

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer

variable {p : Permissions} {c : Site} {m heap : Memory} {sp dst flag : Word}
  {size width pos len : Nat} {changed : Bool}

/-- The register value of the removal flag. -/
def bit (changed : Bool) : Word := if changed then 1 else 0

/-- The saved length, capacity and pointer of the output. -/
structure Header (sp dst : Word) (size len : Nat) (m : Memory) : Prop where
  /-- The output length. -/
  len : readLE m (sp + 56) 8 = word len
  /-- The output capacity, which is the script length. -/
  room : readLE m (sp + 64) 8 = word size
  /-- The output pointer. -/
  dst : readLE m (sp + 104) 8 = dst

end BtcLean.Impl.ISA.RV64.Deletion
