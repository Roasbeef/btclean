import BtcLean.Impl.ISA.RV64.TreePathSpent

/-!
  # What verifyWitnessProgram changes when it decides a Taproot spend on RV64

  The proofs for these spends hold for any inputs of the caller. So the inputs can be all
  bytes in use outside of the stack area and the engine.

  Checked claims:
  * `KeyPassed.spent`: only the argument slots and the pointer to the Taproot data change.
  * `KeyPassed.clear`: the Taproot data lie outside of the stack area.
  * `KeyPassed.free`: they were free before the call.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.ScriptHash (word_bytes)
open BtcLean.Impl.ISA.RV64.WitnessTree (Around)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {S g vm o link : Word}
  {D cost : Nat} {m : Memory} {t : State} {ok : Prop}

/-- One byte as a read. -/
private theorem byte_eq {a b : Memory} {x : Word} (h : readLE a x 1 = readLE b x 1) :
    a x = b x := by
  simp only [readLE, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h
  generalize a x = u at h ⊢
  generalize b x = v at h ⊢
  bv_decide

/-- Outside of the argument slots and the pointer nothing in use has changed. -/
theorem KeyPassed.spent
    (h : KeyPassed p H ⟨S, D, 40⟩ g (Around H S D vm m) vm o link cost ok m t)
    (f : GoFrame p H ⟨S, D, 40⟩ g I m m) :
    GoSpent H S [(S + word 8, 32), (vm + word 424, 8)] cost m t.mem := by
  refine ⟨h.grown, fun x safe off => ?_⟩
  by_cases engine : (x - vm).toNat < 440
  · have far := off (vm + word 424, 8) (.tail _ (.head _))
    have eq : x = vm + word (x - vm).toNat := by
      rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    dsimp only [word] at far
    have away : (x - vm).toNat + 1 ≤ 424 ∨ 432 ≤ (x - vm).toNat := by bv_omega
    have := h.field (x - vm).toNat 1 (by omega) away
    rw [← eq] at this
    exact byte_eq this
  by_cases away : (⟨S, D, 40⟩ : StackArea).Off x
  · exact h.frame.same x ⟨safe, away, Nat.le_of_not_lt engine⟩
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
  obtain ⟨i, lt, rfl⟩ : ∃ i < 8, x = S + word i := ⟨_, near, by
    rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
  exact word_bytes h.outer i lt

/-- The Taproot data lie outside of the stack area. -/
theorem KeyPassed.clear {I : Word → Prop} (h : KeyPassed p H ⟨S, D, 40⟩ g I vm o link cost ok m t)
    (deep : 384 ≤ D) : ∀ i < 72, (⟨S, D, 40⟩ : StackArea).Off (o + word i) ∧
      ((o + word i).toNat < H.floor ∨ S.toNat ≤ (o + word i).toNat) := fun i lt => by
  have off := h.own.off.2 i lt
  have held := h.frame.held.deep
  have place : (o + word i).toNat < H.floor ∨ (S - word 384).toNat ≤ (o + word i).toNat :=
    (h.own.safe.2 i lt).high
  have wall := S.isLt
  generalize o + word i = x at off place ⊢
  have here := x.isLt
  dsimp only [StackArea.Off] at off held place ⊢
  rw [BitVec.toNat_sub, StackArea.below_nat (by rw [StackArea.below_nat (by omega)]; omega),
    StackArea.below_nat (by omega)] at off
  rw [StackArea.below_nat (by omega)] at place
  rw [BitVec.toNat_sub, StackArea.below_nat (by omega)]
  omega

/-- The Taproot data were free before the call. -/
theorem KeyPassed.free (h : KeyPassed p H ⟨S, D, 40⟩ g (Around H S D vm m) vm o link cost ok m t)
    (deep : 384 ≤ D) : ∀ i < 72, ¬H.live m (o + word i) := fun i lt live => by
  have out := h.object.2.2.2.1.flip i lt
  have low := h.own.apart _ ⟨⟨live, (h.own.safe.2 i lt).user, (h.clear deep i lt).2⟩,
    (h.clear deep i lt).1, out⟩
  rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat] at low
  omega

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
