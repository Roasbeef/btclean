import BtcLean.Impl.ISA.ScriptBlock
import BtcLean.Impl.ISA.X86.CheckSigGrowEnter

/-!
  # Publishing the new block of a grown script on x86-64

  After the storage call the function stores the block's address and
  capacity in the object. A script that was inline also gets the biased
  length.

  Checked claims:
  * Both paths leave the fields of a script with a heap block.
  * Only the object changes.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {fs obj a : Word} {n c : Nat}

/-- The path of a script that was inline. -/
theorem publishFirst (code : Linked p m) (block : r 0 = a) (dst : r 3 = obj)
    (want : r 5 = word c) (size : r 12 = word n) (fits : n ≤ c) (small : c < 2 ^ 31)
    (write : UserSpan p.writable obj 32) :
    CheckedArrives p ⟨grow + 173, r, f, m, fs⟩ (fun t => t.pc = grow + 50 ∧ t.fsBase = fs ∧
      (∀ j ∈ [4, 3, 5, 13, 14, 15], t.regs j = r j) ∧ Changes [(obj, 32)] m t.mem ∧
      ScriptBlock t.mem obj a c n) := by
  have ex := (code .capacity).2
  replace code := (code .capacity).1
  simp only [Code.base, Code.image] at code ex
  have low := Counts.low (n := n + 29) (by omega)
  have lowc := Counts.low (n := c) (by omega)
  have w0 : UserSpan p.writable obj 8 := by simpa using write.field 0 8 (by decide)
  have w8 : UserSpan p.writable (obj + 8#64) 4 := write.field 8 4 (by decide)
  have w28 : UserSpan p.writable (obj + 28#64) 4 := write.field 28 4 (by decide)
  x86_block code 50
  x86_norm [block, dst, want, size, show word n + 29#64 = word (n + 29) from Counts.add n 29]
  refine store_next code ex w0 fun code => ?_
  x86_block code 50
  x86_norm [dst, want, lowc]
  refine store_next code ex w8 fun code => ?_
  x86_block code 50
  x86_norm [dst, low]
  refine store_next code ex w28 fun code => ?_
  x86_block code 50
  refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, by simp [put_apply], ?_, ?_⟩
  · exact StackReads.field (StackReads.field (StackReads.fieldTop .refl (by decide)) _
      (by decide)) _ (by decide)
  · refine ⟨?_, ?_, ?_, fits, small⟩
    · x86_norm [low]
    · x86_norm [low]
    · x86_norm [lowc]

/-- The path of a script that already had a block. -/
theorem publishNext (code : Linked p m) (block : r 0 = a) (nonzero : a ≠ 0) (dst : r 3 = obj)
    (want : r 5 = word c) (size : readLE m (obj + 28#64) 4 = word (n + 29)) (fits : n ≤ c)
    (small : c < 2 ^ 31) (write : UserSpan p.writable obj 32) :
    CheckedArrives p ⟨grow + 98, r, f, m, fs⟩ (fun t => t.pc = grow + 50 ∧ t.fsBase = fs ∧
      (∀ j ∈ [4, 3, 5, 12, 13, 14, 15], t.regs j = r j) ∧ Changes [(obj, 32)] m t.mem ∧
      ScriptBlock t.mem obj a c n) := by
  have ex := (code .capacity).2
  replace code := (code .capacity).1
  simp only [Code.base, Code.image] at code ex
  have lowc := Counts.low (n := c) (by omega)
  have live : (a == 0#64) = false := beq_eq_false_iff_ne.mpr nonzero
  have w0 : UserSpan p.writable obj 8 := by simpa using write.field 0 8 (by decide)
  have w8 : UserSpan p.writable (obj + 8#64) 4 := write.field 8 4 (by decide)
  x86_block code 50
  x86_norm [block, dst, want, live]
  refine store_next code ex w0 fun code => ?_
  x86_block code 50
  x86_norm [block, dst, want, lowc, live, ↓reduceIte, Bool.false_eq_true]
  x86_block code 50
  x86_norm [block, dst, want, lowc, live, ↓reduceIte, Bool.false_eq_true]
  refine store_next code ex w8 fun code => ?_
  x86_block code 50
  refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, by simp, ?_, ?_⟩
  · exact StackReads.field (StackReads.fieldTop .refl (by decide)) _ (by decide)
  · refine ⟨?_, ?_, ?_, fits, small⟩
    · x86_norm [size]
    · x86_norm [lowc]
    · x86_norm [lowc]

end BtcLean.Impl.ISA.X86.CheckSig
