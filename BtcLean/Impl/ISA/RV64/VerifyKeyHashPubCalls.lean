import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubScalar

/-!
  # The RV64 DER copy branches

  When both scalar heads are nonzero, the leading-zero loops
  stop on the first load. Each bounds test selects a 32-byte copy.

  Checked claims:
  * The two checked calls select the measured source and destination ranges.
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

/-- The first load of a nonempty integer with nonzero head is nonzero. -/
theorem derHead {start stop : Word} (range : Core.ScriptRange m start stop body)
    (len : body.length = 32) (nonzero : body.head? ≠ some 0) : readLE m start 1 ≠ 0 := by
  cases body with
  | nil => contradiction
  | cons b bs =>
    rw [range.opcode]
    intro eq
    apply nonzero
    have hz := congrArg BitVec.toNat eq
    simp [word] at hz
    exact congrArg some (UInt8.toNat_inj.mp (by change b.toNat = 0; omega))

/-- A full-width first integer reaches the linked left copy call
without adjusting its start address or length. -/
theorem derLeftCall
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (held : PairHeld r q) (src : q 11 = signatureBuffer + 4) (len : q 12 = 32)
    (off : q 22 = 38) (count : q 23 = 32)
    (head : readLE m (signatureBuffer + 4) 1 ≠ 0) :
    CheckedArrives permissions ⟨coreRV64ParseDerLaxBase + 284, q, m⟩ (fun t =>
      t.pc = coreRV64MemcpyPLTBase ∧ ScalarArgs false t.regs ∧ PairHeld r t.regs ∧
      t.regs 22 = 38 ∧ t.regs 23 = 32 ∧ t.mem = m) := by
  rv_window mapped ex
  rw [src]
  refine ⟨pairAccess (by decide), ?_⟩
  rw [ite_eq_left (bne_iff_ne.mpr head)]
  rv_window mapped ex
  rw [len, ite_eq_left (by decide)]
  rv_window mapped ex
  have base := held.2.2.2.2
  rw [base, len]
  exact ⟨_, .refl, rfl, ⟨rfl, held.1.1, rfl, src, len⟩, held, off, count, rfl⟩

/-- The second integer has its own nonzero head and the right call
targets the upper half of the compact input. -/
theorem derRightCall
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (held : PairHeld r q) (off : q 22 = 38) (count : q 23 = 32)
    (head : readLE m (signatureBuffer + 38) 1 ≠ 0) :
    CheckedArrives permissions ⟨coreRV64ParseDerLaxBase + 316, q, m⟩ (fun t =>
      t.pc = coreRV64MemcpyPLTBase ∧ ScalarArgs true t.regs ∧ PairHeld r t.regs ∧
      t.regs 8 = 0 ∧ t.mem = m) := by
  rv_window mapped ex
  rw [count, ite_eq_left (by decide)]
  rv_window mapped ex
  rw [held.2.1, off]
  refine ⟨pairAccess (by decide), ?_⟩
  rw [ite_eq_right (mt beq_iff_eq.mp head)]
  rv_window mapped ex
  rw [count, ite_eq_left (by decide)]
  rv_window mapped ex
  rw [held.2.2.2.2, count]
  exact ⟨_, .refl, rfl, ⟨rfl, held.1.1, rfl, rfl, rfl⟩, held, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
