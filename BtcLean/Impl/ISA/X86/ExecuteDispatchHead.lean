import BtcLean.Impl.ISA.X86.ExecuteSingleReturn

/-!
  # The first 48 bytes of the signature check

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

/-- Zero the first 48 bytes of the active check. -/
def checkHeadMem (m : Memory) (sp : Word) : Memory :=
  let m := clearPair m sp 48
  let m := clearPair m sp 64
  clearPair m sp 80

/-- The linked vector stores stay within the check area while
retaining the returned digest slice. -/
theorem checkHead
    (mapped : Mapped btcdAMD64BaseSigVerifierVerifyBase btcdAMD64BaseSigVerifierVerify m)
    (ex : UserSpan p.executable btcdAMD64BaseSigVerifierVerifyBase
      btcdAMD64BaseSigVerifierVerify.size)
    (write : UserSpan p.writable sp 152) (top : r 4 = sp)
    (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64BaseSigVerifierVerifyBase + 101, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64BaseSigVerifierVerifyBase + 121 ∧ t.mem = checkHeadMem m sp ∧
      t.regs = put r 2 (sp + 48) ∧ t.fsBase = fs) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m1 := (mapped.afterStore 8 0 (safe.storeField 48 8 (by decide))).afterStore
    8 0 (safe.storeField 56 8 (by decide))
  x86_block m1
  simp only [zeroAdd, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m2 := (m1.afterStore 8 0 (safe.storeField 64 8 (by decide))).afterStore
    8 0 (safe.storeField 72 8 (by decide))
  x86_block m2
  simp only [zeroAdd, lo, hi, BitVec.reduceAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
