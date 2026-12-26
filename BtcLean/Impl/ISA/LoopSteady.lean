import BtcLean.Impl.ISA.LoopAdvance

/-!
  # The words of btcd's engine that no opcode changes

  The list of scripts with its index, the saved first stack and the fields for
  the witness program change only between two scripts. This module does not
  depend on the architecture.

  Checked claims:
  * The run of a script leaves these words as they are.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The list of scripts and its index, the saved first stack, and the fields for
the witness program with the record of the script path. -/
def restWords (vm : Word) : List (Word × Nat) := [(vm + 128, 32), (vm + 264, 24), (vm + 384, 48)]

variable {j : Job} {w w' : Turn} {m heap : Memory} {cost : Nat}

/-- The run of a script keeps them. -/
theorem Went.rest (went : Went j w w' cost m heap) (h : Primed j w m) :
    ∀ q ∈ restWords j.pl.vm, ∀ x, Hits q x → heap x = m x := by
  have fits := h.holds.engine.read.1
  have top : 16 ≤ w.a.top := h.area.2
  have core {off n o k : Nat} (mem : (j.pl.vm + word o, k) ∈ stillWords j.pl.vm)
      (inner : o ≤ off ∧ off + n ≤ o + k ∧ o + k ≤ 440)
      (away : (off + n ≤ 160 ∨ 168 ≤ off) ∧ (off + n ≤ 176 ∨ 264 ≤ off)) :
      ∀ x, Hits (j.pl.vm + word off, n) x → heap x = m x := by
    intro x hit
    have wide : Hits (j.pl.vm + word o, k) x := by
      unfold Hits at hit ⊢
      dsimp only at hit ⊢
      have := x.isLt
      have := j.pl.vm.isLt
      rw [BitVec.toNat_sub, BitVec.toNat_add, word, BitVec.toNat_ofNat] at hit ⊢
      omega
    have own := h.holds.still _ mem
    obtain ⟨i, lt, rfl⟩ := wide.offset
    refine went.spent.kept _ (own.safe.2 i lt) fun r one => ?_
    rcases List.mem_append.mp one with one | one
    · simp only [loopWords, List.mem_cons, List.not_mem_nil, or_false] at one
      rcases one with rfl | rfl | rfl
      · exact h.frame.held.off_high (own.off.2 i lt) (by omega)
      · exact Nat.le_of_not_lt fun bad => field_apart fits off n 160 8 (by omega) (by omega) _
          hit bad
      · exact Nat.le_of_not_lt fun bad => field_apart fits off n 176 88 (by omega) (by omega) _
          hit bad
    · exact Nat.le_of_not_lt fun bad => h.holds.clear _ mem r one _ wide bad
  intro q mem
  simp only [restWords, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact core (off := 128) (o := 128) (k := 40) (.head _) (by decide) (by decide)
  · exact core (off := 264) (o := 176) (k := 112) (.tail _ (.head _)) (by decide) (by decide)
  · refine h.fields_kept went.spent fun r one => ?_
    rcases List.mem_append.mp one with one | one
    · simp only [loopWords, List.mem_cons, List.not_mem_nil, or_false] at one
      rcases one with rfl | rfl | rfl
      · have off := h.holds.fields h.frame.off fun r mem => (h.holds.still r mem).off
        intro x hit bad
        obtain ⟨i, lt, rfl⟩ := hit.offset
        exact Nat.not_lt.mpr (h.frame.held.off_high (off.2 i lt) (by omega)) bad
      · exact field_apart fits 384 48 160 8 (by decide) (by decide)
      · exact field_apart fits 384 48 176 88 (by decide) (by decide)
    · exact h.fields_apart (h.holds.owned r one) fun q mem => h.holds.clear q mem r one

/-- A field in one of these words. -/
theorem Went.rest_read (went : Went j w w' cost m heap) (h : Primed j w m) {o k : Nat} (off n : Nat)
    (mem : (j.pl.vm + word o, k) ∈ restWords j.pl.vm)
    (inner : o ≤ off ∧ off + n ≤ o + k ∧ o + k ≤ 440) :
    readLE heap (j.pl.vm + word off) n = readLE m (j.pl.vm + word off) n := by
  obtain ⟨add, rfl⟩ := Nat.exists_eq_add_of_le inner.1
  have := read_part (went.rest h _ mem) (h.holds.engine.read.field o k inner.2.2).1
    (off := add) (k := n) (by omega)
  rwa [BitVec.add_assoc, word, ← BitVec.ofNat_add] at this

end BtcLean.Impl.ISA.Loop
