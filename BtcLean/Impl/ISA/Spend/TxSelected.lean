import BtcLean.Impl.ISA.Spend.TxAccess

/-!
  # The original selected record and the complete input table

  A selected record spans both memory sources. Its script header
  comes from the constructor arguments, its outpoint and sequence
  from the stripped body. The selected input slot still contains the
  original record's address, including when an earlier input is identical.

  Checked claims:
  * All input slots point at their respective records.
  * The selected record and script agree with the selected input.
-/

namespace BtcLean.Impl.ISA.Spend.TxFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Tokenizer (word)

namespace Loader

variable {m : Memory} {body : TxBody} {i : Nat} {input : TxIn}
  {sig pk : List UInt8} {tail : List Segment}
  (l : Loader m body i input sig pk tail)

include l

/-- Every input slot has its intended address, with only the selected slot redirected. -/
theorem slot (j : Nat) (hj : j < body.inputs.val.length) :
    readLE m (0x1000000 + word (8 * j)) 8 = inputPtr i j := by
  by_cases eq : i = j
  · subst j
    have addr : (0x1000000 : Word) + word (8 * i) = 0x1000000 + (word i <<< 3) := by
      apply BitVec.toNat_inj.mp
      have small := hj.trans_le l.bounds.inputs
      rw [(SequenceFixture.slot hj (l.bounds.inputs.trans (by decide))).1, BitVec.toNat_add,
        word, BitVec.toNat_ofNat, show (0x1000000 : Word).toNat = 0x1000000 by decide]
      omega
    rw [addr, l.kept.read, inputPtr, ite_eq_left rfl]
    · unfold memory
      apply Segment.readFieldWith (i := 10 + tail.length) l.front
      simp [SplitFixture.parts, Nat.add_comm 10]
    · intro k hk
      rw [(SequenceFixture.slot hj (l.bounds.inputs.trans (by decide))).1]
      have h := hj.trans_le l.bounds.inputs
      exact .inr (.inr ⟨by omega, by omega⟩)
  · refine slotAt (ptr := inputPtr i) j hj ?_
    intro k hk div
    change k < 8 * body.inputs.val.length at hk
    have small := l.bounds.inputs
    apply l.stored (Segment.listed (i := 6) rfl) k hk
    · change Region (0x1000000 + k)
      exact .inr (.inr ⟨by omega, by omega⟩)
    · change Gap i (0x1000000 + k)
      exact .inr (.inr (.inr ⟨by omega, by omega⟩))

/-- All three script header words retained in the constructor refer to the selected
input's actual script. -/
theorem selectedHeader :
    TxRecord.ScriptAt m 0x4028 0xc000 input.scriptSig.code.val.length := by
  have header {j : Nat} {a value : Word}
      (idx : (SplitFixture.parts i body.inputs.val.length sig pk tail)[j]? =
        some (.field a value)) (lo : 0x4000 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x4060) :
      readLE m a 8 = value :=
    (l.kept.read (fun _ h => .inl ⟨by omega, by omega⟩)).trans
      (Segment.readFieldWith l.front idx)
  rw [l.script]
  exact ⟨header (j := 3) rfl (by decide) (by decide),
    header (j := 4) rfl (by decide) (by decide), header (j := 5) rfl (by decide) (by decide)⟩

/-- The selected record, including its outpoint and sequence, and every byte of
the selected unlocking script agree with the input. -/
theorem selectedData :
    TxRecord.InputAt m 0x4000 0xc000 input ∧
    ∀ k (hk : k < input.scriptSig.code.val.length),
      m (0xc000 + word k) = input.scriptSig.code.val[k].toBitVec := by
  constructor
  · refine TxRecord.selectedFrom ?_ l.selectedHeader
    intro j hj apart
    apply l.stored (Segment.listed (i := 5) rfl) j hj
    · change Region (0x4000 + j)
      exact .inl ⟨by omega, by omega⟩
    · change Gap i (0x4000 + j)
      unfold Gap
      omega
  · rw [l.script]
    intro k hk
    have len := l.sigSmall
    have pos : ((0xc000 : Word) + word k).toNat = 0xc000 + k := by
      rw [word, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
        show (0xc000 : Word).toNat = 0xc000 by decide, Nat.mod_eq_of_lt (by omega)]
    rw [l.kept _ (by rw [pos]; exact .inr (.inl ⟨by omega, by omega⟩))]
    exact SplitFixture.unlockingWith l.front k hk

end Loader

end BtcLean.Impl.ISA.Spend.TxFixture
