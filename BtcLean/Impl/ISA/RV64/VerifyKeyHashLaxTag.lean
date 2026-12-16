import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxPrefix

/-!
  # RV64 INTEGER tag checks

  Checked claims:
  * An exhausted field or a different leading tag selects the common failure epilogue.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open Tokenizer (word)
open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 2048

variable {r q : Nat → Word} {m : Memory} {s t : State}
  {n i k : Nat} {xs ys : List UInt8} {tag : UInt8}

/-- The next tag branch is guarded by the comparison with the recorded end. -/
def tagSite (upper : Bool) : Word := coreRV64ParseDerLaxBase + if upper then 222 else 158

/-- This site checks that the INTEGER length byte exists. -/
def lengthSite (upper : Bool) : Word := coreRV64ParseDerLaxBase + if upper then 242 else 178

/-- The active field position is preserved through a successful tag test. -/
def Positioned (upper : Bool) (r old : Nat → Word) (m : Memory) (n i : Nat) (s : State) : Prop :=
  s.pc = lengthSite upper ∧ Live upper r old n s.regs ∧ s.regs (index upper) = word i ∧ s.mem = m

/-- An empty suffix fails without touching the source. -/
theorem emptyTag {upper : Bool} {old : Nat → Word} (image : Linked m)
    (live : Live upper r old n q) (pos : q (index upper) = word i) (data : Input m n i []) :
    CheckedArrives permissions ⟨tagSite upper, q, m⟩ (Failed r m) := by
  obtain ⟨mapped, ex⟩ := image
  have eq : i = n := data.whole
  cases upper <;> simp only [tagSite, index, Bool.false_eq_true, ite_false, ite_true] at pos ⊢ <;>
    rv_window mapped ex <;> rw [pos, live.2.1, eq, ite_eq_left (by simp)] <;>
    exact ⟨_, .refl, rfl, live.1.1, rfl, rfl⟩

/-- The first unconsumed byte at either position must be an INTEGER tag. -/
theorem testTag {upper : Bool} {old : Nat → Word} (image : Linked m)
    (live : Live upper r old n q) (pos : q (index upper) = word i)
    (data : Input m n i (tag :: xs)) :
    CheckedArrives permissions ⟨tagSite upper, q, m⟩
      (if tag = 2 then Positioned upper r old m n i else Failed r m) := by
  obtain ⟨mapped, ex⟩ := image
  have diff : ¬(word n == word i) = true := fun e => data.live
    (beq_iff_eq.mpr (beq_iff_eq.mp e).symm)
  have bad (ne : tag ≠ 2) : word tag.toNat ≠ 2 := by
    intro eq
    have val := congrArg BitVec.toNat eq
    simp [word] at val
    exact ne (UInt8.toNat_inj.mp (by change tag.toNat = 2; omega))
  cases upper <;> simp only [tagSite, index, Bool.false_eq_true, ite_false, ite_true] at pos ⊢
  · rv_window mapped ex
    rw [pos, live.2.1, ite_eq_right data.live]
    rv_window mapped ex
    rw [live.1.2.1, pos, data.bytes.opcode]
    refine ⟨data.access, ?_⟩
    by_cases ok : tag = 2
    · subst tag
      rw [ite_eq_right (by decide), ite_eq_left (by rfl)]
      exact ⟨_, .refl, rfl, ⟨live.1, live.2.1, rfl, trivial⟩, pos, rfl⟩
    rw [ite_eq_left (bne_iff_ne.mpr (bad ok)), ite_eq_right ok]
    exact ⟨_, .refl, rfl, live.1.1, rfl, rfl⟩
  rv_window mapped ex
  rw [pos, live.2.1, ite_eq_right diff]
  rv_window mapped ex
  rw [live.1.2.1, pos, data.bytes.opcode]
  refine ⟨data.access, ?_⟩
  by_cases ok : tag = 2
  · subst tag
    rw [ite_eq_right (by decide), ite_eq_left (by rfl)]
    exact ⟨_, .refl, rfl, ⟨live.1, live.2.1, rfl, live.2.2.2⟩, pos, rfl⟩
  rw [ite_eq_left (bne_iff_ne.mpr (bad ok)), ite_eq_right ok]
  exact ⟨_, .refl, rfl, live.1.1, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
