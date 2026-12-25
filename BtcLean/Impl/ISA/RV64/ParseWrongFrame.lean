import BtcLean.Impl.ISA.GoSpentFrame
import BtcLean.Impl.ISA.ObjectFields
import BtcLean.Impl.ISA.RV64.ParseRejected

/-!
  # The memory of checkScriptParses up to a malformed push

  checkScriptParses and the tokenizer work in the unused stack of the caller.
  The first argument slots of the caller also belong to them.

  Checked claims:
  * The reads that the parser preserves cover every byte outside these two
    ranges.
  * The stores before the first runtime call stay inside the ranges.
  * Such a change costs the caller nothing.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE store64 DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {a : StackArea} {I : Word → Prop} {m heap start : Memory}
  {r : Nat → Word} {g sp : Word}

/-- The bytes that checkScriptParses may change for a caller at `sp`. -/
def touched (sp : Word) : List (Word × Nat) := [(sp - word 328, 328), (sp + word 8, 16)]

private theorem same_bytes (m : Memory) (a : Word) :
    m a = (readLE m a 8).truncate 8 ∧ m (a + 1) = (readLE m a 8 >>> 8).truncate 8 ∧
      m (a + 2) = (readLE m a 8 >>> 16).truncate 8 ∧
      m (a + 3) = (readLE m a 8 >>> 24).truncate 8 ∧
      m (a + 4) = (readLE m a 8 >>> 32).truncate 8 ∧
      m (a + 5) = (readLE m a 8 >>> 40).truncate 8 ∧
      m (a + 6) = (readLE m a 8 >>> 48).truncate 8 ∧
      m (a + 7) = (readLE m a 8 >>> 56).truncate 8 := by
  simp only [readLE]
  rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide

/-- Two equal words have equal bytes. -/
theorem word_bytes {b : Word} (h : readLE heap b 8 = readLE m b 8) :
    ∀ i < 8, heap (b + word i) = m (b + word i) := by
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := same_bytes heap b
  have ⟨k0, k1, k2, k3, k4, k5, k6, k7⟩ := same_bytes m b
  rw [h] at h0 h1 h2 h3 h4 h5 h6 h7
  intro i lt
  interval_cases i
  · rw [show b + word 0 = b from BitVec.add_zero b]
    exact h0.trans k0.symm
  · exact h1.trans k1.symm
  · exact h2.trans k2.symm
  · exact h3.trans k3.symm
  · exact h4.trans k4.symm
  · exact h5.trans k5.symm
  · exact h6.trans k6.symm
  · exact h7.trans k7.symm

/-- The parser changes only the two ranges. -/
theorem preserved_changes (low : 328 ≤ sp.toNat) (room : sp.toNat + 24 ≤ 2 ^ 64)
    (kept : Parse.Preserved (sp - word 224) m heap) : Changes (touched sp) m heap := by
  intro x out
  have deep := out _ (.head _)
  have args := out _ (.tail _ (.head _))
  have place := x.isLt
  have bound := sp.isLt
  dsimp only at deep args
  by_cases own : (x - sp).toNat < 8
  · have link : readLE heap sp 8 = readLE m sp 8 := by
      have h := kept.1
      rwa [show sp - word 224 + 224 = sp from BitVec.sub_add_cancel _ _] at h
    have same := word_bytes link _ own
    rwa [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm,
      BitVec.sub_add_cancel] at same
  have base (k : Nat) (le : k ≤ 328) : (sp - word k).toNat = sp.toNat - k :=
    StackArea.below_nat (by omega)
  rw [BitVec.toNat_sub, base 328 le_rfl] at deep
  rw [BitVec.toNat_sub, BitVec.toNat_add, word, BitVec.toNat_ofNat] at args
  rw [BitVec.toNat_sub] at own
  have spill : Next.frame (sp - word 224) = sp - word 328 := by
    rw [Next.frame, word, word]
    bv_omega
  have at_ {b : Word} {k : Nat} (away : k ≤ (x - b).toNat) : DisjointRead b k x 1 := by
    intro i hi
    obtain rfl : i = 0 := by omega
    simpa using away
  refine byte_same (kept.2 x 1 (at_ ?_) ?_)
  · rw [BitVec.toNat_sub, base 224 (by omega)]
    omega
  · rw [spill]
    refine at_ ?_
    rw [BitVec.toNat_sub, base 328 le_rfl]
    omega

/-- The tokenizer's stores before a runtime call stay in the unused stack. -/
theorem spilled_changes (stack : r 2 = sp - word 224) (tok : r 10 = sp - word 224 + 112) :
    Changes (touched sp) m (Next.spilled r m) := by
  have link : Next.frame (r 2) = sp - word 328 + word 0 := by
    rw [stack, Next.frame, word, word, word]
    bv_omega
  have ordinal : r 10 + 32 = sp - word 328 + word 248 := by
    rw [tok, word, word, word]
    bv_omega
  have slot : Next.frame (r 2) + 112 = sp - word 328 + word 112 := by
    rw [stack, Next.frame, word, word, word]
    bv_omega
  unfold Next.spilled Next.advanced
  exact ((Changes.store (.head _) (by decide) link _ _).trans
    (Changes.store (.head _) (by decide) ordinal _ _)).trans
    (Changes.store (.head _) (by decide) slot _ _)

/-- They spare the saved link of checkScriptParses. -/
theorem spilled_link {b : Word} (stack : r 2 = b) (tok : r 10 = b + 112) :
    readLE (Next.spilled r m) b 8 = readLE m b 8 := by
  have slot : Next.frame b + 112 = b + 8 := by
    rw [Next.frame, BitVec.add_assoc]
    rfl
  have zero : b + word 0 = b := BitVec.add_zero b
  have apart (off n : Nat) (gap : 8 ≤ off) (small : off + n ≤ 248) :
      DisjointRead (b + word off) n b 8 := by
    intro i hi
    rw [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega
  have low : DisjointRead (Next.frame b) 8 b 8 := by
    have := (Parse.below b).field 0 8 (by decide)
    rwa [show b + BitVec.ofNat 64 0 = b from zero] at this
  unfold Next.spilled Next.advanced
  rw [stack, tok, slot, show b + 112 + 32 = b + word 144 from BitVec.add_assoc _ _ _]
  exact ((apart 8 8 (by decide) (by decide)).read_store _ _).trans
    (((apart 144 4 (by decide) (by decide)).read_store _ _).trans (low.read_store _ _))

/-- A change of these ranges is free for the caller. -/
theorem touched_spent (f : GoFrame p H a g I start m) (deep : 328 ≤ a.depth) (slots : 24 ≤ a.top)
    (writes : Changes (touched a.sp) m heap) :
    GoSpent H a.sp [(a.sp + word 8, 16)] 0 m heap := by
  refine GoSpent.changed f writes deep le_rfl fun x mine r one => ?_
  obtain rfl := List.mem_singleton.mp one
  exact f.held.off_high (f.held.records x mine) (by omega)

/-- The argument slots hold no input. -/
theorem touched_spare (f : GoFrame p H a g I start m) (slots : 24 ≤ a.top) :
    ∀ x, I x → Outside [(a.sp + word 8, 16)] x := by
  intro x mem r one
  obtain rfl := List.mem_singleton.mp one
  exact f.spare (l := 8) (n := 16) (by omega) x mem

end BtcLean.Impl.ISA.RV64.ScriptHash
