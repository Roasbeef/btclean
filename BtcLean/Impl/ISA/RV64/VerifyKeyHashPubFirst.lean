import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubFields

/-!
  # The RV64 DER sequence and first integer

  The first length branch uses the signature prefix from the call.
  The two short-form length fields select the ordinary offset at
  the first byte, before the parser reads the second integer.

  Checked claims:
  * The 70-byte prefix passes the tag, length and range tests.
  * The parser reaches the second INTEGER with a 32-byte first field.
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

/-- The copy loop needs the original input, output, context and
temporary pointers after the length checks consume the other registers. -/
def PairHeld (r q : Nat → Word) : Prop :=
  DerLive r q ∧ q 9 = signatureBuffer ∧ q 18 = sigObject ∧
    q 20 = coreRV64SecpContextSlotBase ∧ q 21 = derInput

/-- All scalar and header reads fit inside the 70-byte source. -/
theorem pairAccess {addr : Word} (fit : 0x4000000 ≤ addr.toNat ∧ addr.toNat + 1 ≤ 0x90000000) :
    DataAccess permissions.readable addr 1 :=
  ⟨Nat.mod_one _, (poolSpan fit).mono fun _ live => live.1⟩

/-- A 70-byte input with these header bytes reaches the first
payload bounds check with the first field starting at offset four. -/
theorem derFirst
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (held : PairHeld r q) (len : q 8 = 70) (fields : PairMemory m left right) :
    CheckedArrives permissions ⟨coreRV64ParseDerLaxBase + 82, q, m⟩ (fun t =>
      t.pc = coreRV64ParseDerLaxBase + 218 ∧ PairHeld r t.regs ∧
      t.regs 8 = 70 ∧ t.regs 12 = 32 ∧ t.regs 15 = 4 ∧ t.mem = m) := by
  obtain ⟨tag, width, integer, count, _⟩ := fields
  have src := held.2.1
  rv_window mapped ex
  rw [len, ite_eq_right (by decide)]
  rv_window mapped ex
  rw [src, tag]
  refine ⟨pairAccess (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  rv_window mapped ex
  rw [len, ite_eq_right (by decide)]
  rv_window mapped ex
  rw [src, width]
  refine ⟨pairAccess (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window mapped ex
  rw [len, ite_eq_right (by decide)]
  rv_window mapped ex
  erw [src, integer]
  refine ⟨pairAccess (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window mapped ex
  rw [len, ite_eq_right (by decide)]
  rv_window mapped ex
  erw [src, count]
  refine ⟨pairAccess (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window mapped ex
  rw [len, ite_eq_right (by decide)]
  exact ⟨_, .refl, rfl, held, len, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
