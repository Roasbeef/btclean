import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Resume

/-!
  # The common RV64 encoding return

  Success enters at the instruction that sets the result to one.
  Failure skips that instruction.

  Checked claims:
  * Both paths check the saved guard and restore the calling registers.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open Tokenizer (word)
open BtcLean.Secp256k1

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {p : Word} {xs : List UInt8}
  {i j a b : Nat} {ok : Bool}
open BtcLean.Script (Flags)
open VerifyWitness (away)
open VerifySequenceFixture (imageIndex executable kept)
open Scan (Framed)

variable {flags : Flags} {ptr address array : Word} {hash key : List UInt8}
  {s t : State} {n : Nat} {heap : Memory}

/-- A failed strict call still restores all saved words, checks
the guard and returns to the original aligned link with zero. -/
theorem failed (image : Caller m) (live : EncodingLive r q) (saved : EncodingSaved r m)
    (top : r 2 = checkFrame) (even : r 1 &&& ~~~1 = r 1)
    (guard : readLE m 0x6028 8 = 0xc0ffee) (zero : q 10 = 0) :
    Returns permissions ⟨coreRV64CheckSignatureEncodingBase + 106, q, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 0 ∧ t.mem = m) := by
  obtain ⟨mapped, ex⟩ := image
  have exec : Need (some permissions)
      (fun p => TextAccess p coreRV64CheckSignatureEncodingBase
        coreRV64CheckSignatureEncoding.size) := Need.some.mpr ex
  obtain ⟨stack, cell, gp, tp, s7, s8, s9, s10, s11⟩ := live
  obtain ⟨canary, link, s0, s1, s2, s3, s4, s5, s6⟩ := saved
  change RunToRetC (some permissions) _ _
  rv_block mapped
  rw [stack, cell, canary, guard]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rw [stack]
  iterate 8 refine ⟨access (by decide), ?_⟩
  rw [link, even, s0, s1, s2, s3, s4, s5, s6]
  exact ⟨rfl, ⟨rfl, top.symm, gp, tp, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, s7, s8, s9, s10, s11⟩, zero, trivial⟩

/-- Either choice of epilogue returns the selected bit and
preserves the precise memory reached by that branch. -/
theorem epilogue (image : Caller s.mem) (live : EncodingLive r s.regs)
    (saved : EncodingSaved r s.mem) (top : r 2 = checkFrame)
    (even : r 1 &&& ~~~1 = r 1) (guard : readLE s.mem 0x6028 8 = 0xc0ffee)
    (exit : Exit ok s) :
    Returns permissions s (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧
      t.regs 10 = (if ok then 1 else 0) ∧ t.mem = s.mem) := by
  cases ok
  · have ret := failed image live saved top even guard exit.2
    rw [← exit.1] at ret
    exact ret
  have ret := returnSignatureEncoding image.1 image.2 live saved top even guard
  have pc : s.pc = coreRV64CheckSignatureEncodingBase + 104 := exit
  rw [← pc] at ret
  exact ret

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66
