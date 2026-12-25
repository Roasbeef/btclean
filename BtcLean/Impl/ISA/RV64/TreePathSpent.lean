import BtcLean.Impl.ISA.GoSpent
import BtcLean.Impl.ISA.RV64.ParseWrongFrame
import BtcLean.Impl.ISA.RV64.TreePathPassed

/-!
  # What verifyWitnessProgram changes before a tapscript runs on RV64

  The check of the commitment is proved for any inputs of the caller. So the inputs
  can be all bytes in use outside of the stack area and the engine. With this choice
  the proof says that nothing else in use changes.

  Checked claims:
  * `Around.frame` and `Around.engine`: these bytes can be the inputs.
  * `spentOf`: only the argument slots and the pointer to the Taproot data change.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessTree

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner word_bytes)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {S g link vm wit cap o : Word}
  {D k n cost : Nat} {m heap : Memory} {t : State}

/-- A byte in use outside of the stack area and the engine. -/
structure Around (H : GoHeap) (S : Word) (D : Nat) (vm : Word) (m : Memory) (x : Word) : Prop where
  /-- It is in use, and a call leaves it alone. -/
  safe : H.Safe S m x
  /-- It lies outside of the stack area. -/
  off : (⟨S, D, 40⟩ : StackArea).Off x
  /-- It is not in the engine. -/
  apart : 440 ≤ (x - vm).toNat

/-- The inputs of a routine lie around it. -/
theorem Around.of (f : GoFrame p H ⟨S, D, 40⟩ g I m m) (own : GoOwned p H ⟨S, D, 40⟩ I vm 440 m) :
    ∀ x, I x → Around H S D vm m x := fun x mem => ⟨f.safe x mem, f.off x mem, own.apart x mem⟩

/-- All these bytes can be inputs. -/
theorem Around.frame (f : GoFrame p H ⟨S, D, 40⟩ g I m m)
    (own : GoOwned p H ⟨S, D, 40⟩ I vm 440 m) :
    GoFrame p H ⟨S, D, 40⟩ g (Around H S D vm m) m m :=
  { f with
    guard := ⟨f.guard.1, f.guard.2.1, f.guard.2.2.mono (Around.of f own)⟩
    off := fun _ mem => mem.off
    same := fun _ _ => rfl
    safe := fun _ mem => mem.safe }

/-- The engine still belongs to the routine. -/
theorem Around.engine (own : GoOwned p H ⟨S, D, 40⟩ I vm 440 m) :
    GoOwned p H ⟨S, D, 40⟩ (Around H S D vm m) vm 440 m :=
  { own with apart := fun _ mem => mem.apart }

/-- An address in a range as a sum. -/
private theorem at_offset {x b : Word} {n : Nat} (lt : (x - b).toNat < n) :
    ∃ i < n, x = b + word i :=
  ⟨_, lt, by
    rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

/-- Before the script runs, only the argument slots and the pointer to the Taproot
data have changed. -/
theorem spentOf (h : WitnessKeyPath.Filled p H S g D (Around H S D vm m) vm o wit cap link k n m t)
    (f : GoFrame p H ⟨S, D, 40⟩ g I m m)
    (rest : Rests p H (S - word 384) g (D - 384) (Joined (Around H S D vm m) vm o) t.mem cost
      heap) :
    GoSpent H S [(S + word 8, 32), (vm + word 424, 8)] (H.charge 72 + cost) m heap := by
  refine ⟨h.grown.trans rest.grown, fun x safe off => ?_⟩
  by_cases engine : (x - vm).toNat < 440
  · refine (rest.frame.same x (.inl (.inr engine))).trans ?_
    by_cases low : (x - vm).toNat < 424
    · exact h.same x (.inr low)
    have far := off (vm + word 424, 8) (.tail _ (.head _))
    dsimp only at far
    have high : (x - (vm + word 432)).toNat < 8 := by
      dsimp only [word] at far ⊢
      bv_omega
    obtain ⟨i, lt, rfl⟩ := at_offset high
    exact word_bytes (h.final 432 8 (by decide) (by decide)) i lt
  by_cases away : (⟨S, D, 40⟩ : StackArea).Off x
  · have mem : Around H S D vm m x := ⟨safe, away, Nat.le_of_not_lt engine⟩
    exact (rest.frame.same x (.inl (.inl mem))).trans (h.same x (.inl mem))
  have floor := f.held.deep
  have top := (f.held.base f.held.write).1
  have far := off (S + word 8, 32) (.head _)
  unfold StackArea.Off at away
  dsimp only at floor top far away
  have sp := S.isLt
  have place := x.isLt
  have near : (x - S).toNat < 8 := by
    rw [BitVec.toNat_sub, StackArea.below_nat (by omega)] at away
    rw [BitVec.toNat_sub, BitVec.toNat_add, word, BitVec.toNat_ofNat] at far
    rw [BitVec.toNat_sub]
    rcases safe.high with low | high <;> omega
  obtain ⟨i, lt, rfl⟩ := at_offset near
  have outer := rest.outer.trans h.slots.2.2
  rw [show S - word 384 + word 384 = S from BitVec.sub_add_cancel _ _] at outer
  exact word_bytes outer i lt

end BtcLean.Impl.ISA.RV64.WitnessTree
