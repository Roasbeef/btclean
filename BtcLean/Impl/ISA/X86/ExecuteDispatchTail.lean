import BtcLean.Impl.ISA.X86.ExecuteDispatchHead

/-!
  # The final overlapping vector clear

  Checked claims:
  * The verifier clears the local check with the two halves
    of the zero vector.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- Zero the remaining 56 bytes of the active check. -/
def checkTailMem (m : Memory) (sp : Word) : Memory :=
  let m := clearPair m sp 96
  let m := clearPair m sp 112
  let m := clearPair m sp 128
  clearPair m sp 136

/-- The linked vector stores stay within the check area while
retaining the returned digest slice. -/
theorem checkTail
    (mapped : Mapped btcdAMD64BaseSigVerifierVerifyBase btcdAMD64BaseSigVerifierVerify m)
    (ex : UserSpan p.executable btcdAMD64BaseSigVerifierVerifyBase
      btcdAMD64BaseSigVerifierVerify.size)
    (write : UserSpan p.writable sp 152) (dest : r 2 = sp + 48)
    (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64BaseSigVerifierVerifyBase + 121, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64BaseSigVerifierVerifyBase + 141 ∧ t.mem = checkTailMem m sp ∧
      t.regs = r ∧ t.fsBase = fs) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [dest, zeroAdd, lo, hi, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m1 := (mapped.afterStore 8 0 (safe.storeField 96 8 (by decide))).afterStore
    8 0 (safe.storeField 104 8 (by decide))
  x86_block m1
  simp only [dest, zeroAdd, lo, hi, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m2 := (m1.afterStore 8 0 (safe.storeField 112 8 (by decide))).afterStore
    8 0 (safe.storeField 120 8 (by decide))
  x86_block m2
  simp only [dest, zeroAdd, lo, hi, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m3 := (m2.afterStore 8 0 (safe.storeField 128 8 (by decide))).afterStore
    8 0 (safe.storeField 136 8 (by decide))
  x86_block m3
  simp only [dest, zeroAdd, lo, hi, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
