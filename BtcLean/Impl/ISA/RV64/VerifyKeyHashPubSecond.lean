import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubFirst

/-!
  # The RV64 DER second integer

  The first field ends at byte 36. The second header advances
  the offset to 38, leaving exactly 32 bytes for the last scalar.

  Checked claims:
  * The last bounds check accepts the second length and selects both payloads.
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

open Core.SecpParse (Pair32 CompactResult compactCode compactOutput)
open VerifySequencePool (respond move)
open BtcLean.Impl.ISA.TokenizerImages

variable {left right body : List UInt8} {p z y x d e f g : State}

/-- Both fields fit in the source at the start of the scalar copy loops. -/
theorem derSecond
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (held : PairHeld r q) (len : q 8 = 70) (first : q 12 = 32) (off : q 15 = 4)
    (fields : PairMemory m left right) :
    CheckedArrives permissions ⟨coreRV64ParseDerLaxBase + 218, q, m⟩ (fun t =>
      t.pc = coreRV64ParseDerLaxBase + 284 ∧ PairHeld r t.regs ∧
      t.regs 11 = signatureBuffer + 4 ∧ t.regs 12 = 32 ∧
      t.regs 22 = 38 ∧ t.regs 23 = 32 ∧ t.mem = m) := by
  obtain ⟨_, _, _, _, tag, count, _⟩ := fields
  have src := held.2.1
  rv_window mapped ex
  rw [len, first, off, ite_eq_right (by decide)]
  rv_window mapped ex
  erw [src, tag]
  refine ⟨pairAccess (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window mapped ex
  rw [len, ite_eq_right (by decide)]
  rv_window mapped ex
  erw [src, count]
  refine ⟨pairAccess (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window mapped ex
  rw [len, ite_eq_left (by decide)]
  rv_window mapped ex
  rw [first, ite_eq_left (by decide)]
  exact ⟨_, .refl, rfl, held, by rw [src, off]; rfl, first, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
