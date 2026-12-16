import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubCompact

/-!
  # Returning from the RV64 lax DER parser

  The parser checks its own guard before restoring the verifier.
  When the length is zero it returns without reading a byte from
  the signature vector.

  Checked claims:
  * The common return reloads the original link and eight saved registers.
  * Length zero takes that return with integer result zero.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {hash signature key : List UInt8} {s t u v w : State} {digest : Hash256}

open BtcLean.Secp256k1
open Core.SecpParse (KeyResult keyResult keyCode keyOutput keyOutput_length ZeroResult zero)
open VerifySequenceFixture (readable writable executable)

variable {encode : Point → Vector UInt8 64} {output : List UInt8} {code : Nat}

open Core.SequencePool (signatureBuffer)
variable {a b c out : State}

/-- The parser verifies its saved guard, keeps the result register
and restores the verifier through the original link. -/
theorem derReturn
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (live : DerLive r q) (saved : DerSaved r m)
    (top : r 2 = pubFrame) (even : r 1 &&& ~~~1 = r 1)
    (guard : readLE m 0x6028 8 = 0xc0ffee) :
    Returns permissions ⟨coreRV64ParseDerLaxBase + 98, q, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = q 10 ∧ t.mem = m) := by
  have exec : Need (some permissions)
      (fun p => TextAccess p coreRV64ParseDerLaxBase coreRV64ParseDerLax.size) :=
    Need.some.mpr ex
  obtain ⟨stack, cell, gp, tp, s8, s9, s10, s11⟩ := live
  obtain ⟨link, s0, s1, s2, s3, s4, s5, s6, s7, canary⟩ := saved
  change RunToRetC (some permissions) _ _
  rv_block mapped
  rw [stack, cell, canary, guard]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rw [stack]
  iterate 9 refine ⟨access (by decide), ?_⟩
  rw [link, even, s0, s1, s2, s3, s4, s5, s6, s7]
  exact ⟨rfl, ⟨rfl, top.symm, gp, tp, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, s8, s9, s10, s11⟩, trivial⟩

/-- The first length test returns zero for an empty body after
the compact initialization call. -/
theorem derEmpty
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (live : DerLive r q) (saved : DerSaved r m)
    (top : r 2 = pubFrame) (even : r 1 &&& ~~~1 = r 1)
    (guard : readLE m 0x6028 8 = 0xc0ffee) (empty : q 8 = 0) :
    Returns permissions ⟨coreRV64ParseDerLaxBase + 82, q, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 0 ∧ t.mem = m) := by
  have exec : Need (some permissions)
      (fun p => TextAccess p coreRV64ParseDerLaxBase coreRV64ParseDerLax.size) :=
    Need.some.mpr ex
  change RunToRetC (some permissions) _ _
  rv_block mapped
  rw [empty, ite_eq_left (by decide)]
  exact derReturn (q := put q 10 0) mapped ex live saved top even guard

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
