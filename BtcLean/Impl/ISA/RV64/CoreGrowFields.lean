import BtcLean.Impl.ISA.RV64.CoreGrowEnter
import BtcLean.Impl.ISA.ScriptBlock

/-!
  # Publishing the new block of a grown script on RV64

  After the storage call the function stores the block's address and
  capacity in the object. A script that was inline also gets the biased
  length.

  Checked claims:
  * Both paths leave the fields of a script with a heap block.
  * Only the object changes.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open X86 (Counts.low Counts.value StackReads.field StackReads.fieldTop)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {obj a : Word} {n c : Nat}

/-- The path of a script that was inline. -/
theorem publishFirst (code : Linked p m) (block : r 20 = a) (dst : r 8 = obj)
    (want : r 9 = word c) (size : r 18 = word (n + 29)) (fits : n ≤ c) (small : c < 2 ^ 31)
    (write : Span p.writable obj 32) (even : obj.toNat % 8 = 0) :
    CheckedArrives p ⟨grow + 134, r, m⟩ (fun t => t.pc = grow + 46 ∧ t.regs = r ∧
      Changes [(obj, 32)] m t.mem ∧ ScriptBlock t.mem obj a c n) := by
  have ex := (code .capacity).2
  replace code := (code .capacity).1
  simp only [Code.base, Code.image] at code ex
  have low := Counts.low (n := n + 29) (by omega)
  have lowc := Counts.low (n := c) (by omega)
  have w0 := first_access write even 8 (by decide) (by decide)
  have w8 := field_access write even 8#64 4 (by decide) (by decide)
  have w28 := field_access write even 28#64 4 (by decide) (by decide)
  rv_block code 46
  rv_norm [block, dst]
  refine store_next code ex w0 fun code => ?_
  rv_block code 46
  rv_norm [dst, want]
  refine store_next code ex w8 fun code => ?_
  rv_block code 46
  rv_norm [dst, size]
  refine store_next code ex w28 fun code => ?_
  rv_block code 46
  refine ⟨_, .refl, rfl, rfl, ?_, ?_⟩
  · exact StackReads.field (StackReads.field (StackReads.fieldTop .refl (by decide)) _
      (by decide)) _ (by decide)
  · refine ⟨?_, ?_, ?_, fits, small⟩ <;> dsimp only <;> rv_norm [low, lowc]

/-- The path of a script that already had a block. -/
theorem publishNext (code : Linked p m) (block : r 10 = a) (nonzero : a ≠ 0) (dst : r 8 = obj)
    (want : r 9 = word c) (size : readLE m (obj + 28#64) 4 = word (n + 29)) (fits : n ≤ c)
    (small : c < 2 ^ 31) (write : Span p.writable obj 32) (even : obj.toNat % 8 = 0) :
    CheckedArrives p ⟨grow + 94, r, m⟩ (fun t => t.pc = grow + 46 ∧ t.regs = r ∧
      Changes [(obj, 32)] m t.mem ∧ ScriptBlock t.mem obj a c n) := by
  have ex := (code .capacity).2
  replace code := (code .capacity).1
  simp only [Code.base, Code.image] at code ex
  have lowc := Counts.low (n := c) (by omega)
  have live : (a == 0#64) = false := beq_eq_false_iff_ne.mpr nonzero
  have w0 := first_access write even 8 (by decide) (by decide)
  have w8 := field_access write even 8#64 4 (by decide) (by decide)
  rv_block code 46
  rv_norm [block, dst]
  refine store_next code ex w0 fun code => ?_
  rv_block code 46
  rv_norm [block, live]
  rv_block code 46
  rv_norm [dst, want]
  refine store_next code ex w8 fun code => ?_
  rv_block code 46
  refine ⟨_, .refl, rfl, rfl, ?_, ?_⟩
  · exact StackReads.field (StackReads.fieldTop .refl (by decide)) _ (by decide)
  · refine ⟨?_, ?_, ?_, fits, small⟩ <;> dsimp only <;> rv_norm [size, lowc]

end BtcLean.Impl.ISA.RV64.CoreSpend
