import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Input

/-!
  # The RV64 strict helper's checked return

  The guard and incoming return link are the only saved words.
  Both successful and failed signatures select the same final
  return instructions.

  Checked claims:
  * The two stores preserve all reads outside the 32-byte frame.
  * The linked epilogue checks the guard and restores the caller.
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

/-- Only the incoming link and the guard are spilled. -/
def spills (m : Memory) (r : Nat → Word) : Memory :=
  store64 (store64 m (frame + 8) 0xc0ffee) (frame + 24) (r 1)

/-- All memory outside the helper's 32-byte frame is preserved. -/
theorem spills_frame (m : Memory) (r : Nat → Word) : Scan.Framed m (spills m r) frame 32 := by
  unfold spills
  iterate 2
    apply Scan.Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The two saved values and the original guard remain readable. -/
theorem saved (r : Nat → Word) (guard : readLE m 0x6028 8 = 0xc0ffee) :
    readLE (spills m r) (frame + 8) 8 = 0xc0ffee ∧
    readLE (spills m r) (frame + 24) 8 = r 1 ∧ readLE (spills m r) 0x6028 8 = 0xc0ffee := by
  refine ⟨?_, ?_, ((spills_frame m r) 0x6028 8 (VerifyWitness.away (by decide))).trans guard⟩ <;>
    simp (disch := decide) only [spills, store64, DisjointRead.read_field, Scan.read_eight]

/-- The original call link, stack, platform and callee-saved
registers return along with the measured strict-encoding bit. -/
theorem finish (image : Linked m) (live : Live r q) (top : r 2 = encodingFrame)
    (even : r 1 &&& ~~~1 = r 1) (value : q 10 = (if ok then 1 else 0))
    (guard : readLE m 0x6028 8 = 0xc0ffee) :
    Returns permissions ⟨coreRV64IsValidSignatureEncodingBase + 48, q, spills m r⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧
      t.regs 10 = (if ok then 1 else 0) ∧ t.mem = spills m r) := by
  have mapped := (spills_frame m r).mapped (VerifyWitness.away (by decide +kernel)) image.1
  have exec : Need (some permissions)
      (fun p => TextAccess p coreRV64IsValidSignatureEncodingBase
        coreRV64IsValidSignatureEncoding.size) := Need.some.mpr image.2
  obtain ⟨stack, cell, gp, tp, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := live
  obtain ⟨canary, link, wordAt⟩ := saved r guard
  change RunToRetC (some permissions) _ _
  rv_block mapped
  rw [stack, cell, canary, wordAt]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rw [stack, link, even]
  exact ⟨access (by decide), rfl,
    ⟨rfl, top.symm, gp, tp, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩,
    value, trivial⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66
