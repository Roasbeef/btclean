import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxTag

/-!
  # RV64 INTEGER length bytes

  Checked claims:
  * Both INTEGERs use the actual high bit of the byte after a checked tag.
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

/-- The short form goes directly to its payload bound test. -/
def boundSite (upper : Bool) : Word := coreRV64ParseDerLaxBase + if upper then 272 else 208

/-- The extended form first checks the count of available length bytes. -/
def longSite (upper : Bool) : Word := coreRV64ParseDerLaxBase + if upper then 476 else 414

/-- Each branch starts with the measured tag and the cursor after both bytes. -/
def Loaded (upper : Bool) (r old : Nat → Word) (m : Memory) (n i : Nat)
    (b : UInt8) (s : State) : Prop :=
  s.pc = (if b.toNat < 128 then boundSite upper else longSite upper) ∧
  Live upper r old n s.regs ∧ s.regs (index upper) = word (i + 2) ∧
  s.regs 14 = word b.toNat ∧ s.regs (width upper) = word b.toNat ∧ s.mem = m

/-- A tag without a length byte cannot enter the reader. -/
theorem noLength {upper : Bool} {old : Nat → Word} (image : Linked m)
    (live : Live upper r old n q) (pos : q (index upper) = word i)
    (data : Input m n (i + 1) []) :
    CheckedArrives permissions ⟨lengthSite upper, q, m⟩ (Failed r m) := by
  obtain ⟨mapped, ex⟩ := image
  have eq : word i + 1 = word n := (offset i 1).trans (congrArg word data.whole)
  cases upper <;>
    simp only [lengthSite, index, Bool.false_eq_true, ite_false, ite_true] at pos ⊢ <;>
    rv_window mapped ex <;> rw [pos, live.2.1, eq, ite_eq_left (by simp)] <;>
    exact ⟨_, .refl, rfl, live.1.1, live.2.2.1, rfl⟩

/-- Both readers test the cursor before loading and sign-extending the length byte. -/
theorem load {upper : Bool} {old : Nat → Word} (image : Linked m)
    (live : Live upper r old n q) (pos : q (index upper) = word i)
    (data : Input m n (i + 1) (tag :: xs)) :
    CheckedArrives permissions ⟨lengthSite upper, q, m⟩ (Loaded upper r old m n i tag) := by
  obtain ⟨mapped, ex⟩ := image
  have step : word i + 1 = word (i + 1) := offset i 1
  have diff : ¬(word n == word (i + 1)) = true := fun e => data.live
    (beq_iff_eq.mpr (beq_iff_eq.mp e).symm)
  have addr : word (i + 1) + signatureBuffer = signatureBuffer + word (i + 1) :=
    BitVec.add_comm _ _
  cases upper <;>
    simp only [lengthSite, index, Bool.false_eq_true, ite_false, ite_true] at pos ⊢ <;>
    rv_window mapped ex <;> rw [pos, live.2.1, step, ite_eq_right diff] <;>
    rv_window mapped ex <;> rw [live.1.2.1, pos, addr, data.bytes.opcode] <;>
    refine ⟨data.access, _, .refl, ?_, ⟨live.1, live.2.1, live.2.2.1, live.2.2.2⟩,
      offset i 2, rfl, rfl, rfl⟩ <;>
    by_cases small : tag.toNat < 128
  all_goals
    first
    | rw [ite_eq_right (Short.nonnegative small), ite_eq_left small]; rfl
    | rw [ite_eq_left (negative (tag := tag) (by omega)), ite_eq_right small]; rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
