import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxLive

/-!
  # The RV64 lax SEQUENCE tag

  Checked claims:
  * The parser guards both header bytes and rejects missing or incorrect tags.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open Tokenizer (word)
open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {s t : State}
  {n i k : Nat} {xs ys : List UInt8} {tag : UInt8}

/-- A successful first tag test still has the complete original buffer. -/
def Start (r : Nat → Word) (m : Memory) (n : Nat) (s : State) : Prop :=
  s.pc = coreRV64ParseDerLaxBase + 134 ∧ PairHeld r s.regs ∧ s.regs 8 = word n ∧
    s.regs 10 = 0 ∧ s.mem = m

/-- The helper fails on an empty operand, otherwise branching on the actual first byte. -/
theorem head (image : Linked m) (held : PairHeld r q) (total : q 8 = word n)
    (data : Input m n 0 xs) :
    CheckedArrives permissions ⟨coreRV64ParseDerLaxBase + 82, q, m⟩
      (if xs.head? = some 0x30 then Start r m n else Failed r m) := by
  obtain ⟨mapped, ex⟩ := image
  rv_window mapped ex
  cases xs with
  | nil =>
    have eq : n = 0 := data.whole.symm
    rw [total, eq, ite_eq_left (by decide), ite_eq_right (by decide)]
    exact ⟨_, .refl, rfl, held.1, rfl, rfl⟩
  | cons b tail =>
    erw [total, ite_eq_right (fun e => data.live (beq_iff_eq.mpr (beq_iff_eq.mp e).symm))]
    rv_window mapped ex
    have tag : readLE m signatureBuffer 1 = word b.toNat := by
      simpa [word] using data.bytes.opcode
    rw [held.2.1, tag]
    refine ⟨pairAccess (by decide), ?_⟩
    by_cases ok : b = 0x30
    · subst b
      rw [ite_eq_left (by decide), ite_eq_left (by rfl)]
      exact ⟨_, .refl, rfl, held, total, rfl, rfl⟩
    have bad : ¬(word b.toNat == 48) = true := by
      intro eq
      have val := congrArg BitVec.toNat (beq_iff_eq.mp eq)
      simp [word] at val
      exact ok (UInt8.toNat_inj.mp (by change b.toNat = 48; omega))
    rw [ite_eq_right bad, ite_eq_right (by simpa using ok)]
    exact ⟨_, .refl, rfl, held.1, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
