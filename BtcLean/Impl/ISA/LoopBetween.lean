import BtcLean.Impl.ISA.LoopRebuild

/-!
  # What btcd's Step stores itself

  Step writes to its argument slot, to the tokenizer record and to the opcode
  index. This module does not depend on the architecture.

  Checked claims:
  * These stores keep the inputs, the stack area, the words of the current
    script and the state of the Script rule.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context ExecState)

/-- The words that Step stores itself: its argument slot, the opcode index and
the tokenizer record. -/
def stepWords (sp vm : Word) : List (Word × Nat) :=
  [(sp + word 8, 8), (vm + 160, 8), (vm + 176, 88)]

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g conds : Word} {I : Word → Prop}
  {ctx : Context} {pl : Place} {room cost : Nat} {st : ExecState} {m heap : Memory}

/-- A part of an object that the routine owns. -/
theorem owned_part {o : Word} {n off k : Nat} (h : GoOwned p H a I o n m) (fits : off + k ≤ n) :
    GoOwned p H a I (o + word off) k m where
  read := h.read.field off k fits
  write := h.write.field off k fits
  safe := h.safe.field off k fits
  off := h.off.field off k fits
  apart x mem := by
    have := h.apart x mem
    have := h.read.1
    have := x.isLt
    have := o.isLt
    rw [BitVec.toNat_sub] at *
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega

/-- The routine owns the two words of the engine that Step stores. -/
theorem Holds.steps (h : Holds p H a I ctx pl conds room st m) :
    GoOwned p H a I (pl.vm + 160) 8 m ∧ GoOwned p H a I (pl.vm + 176) 112 m := by
  refine ⟨?_, h.still (pl.vm + 176, 112) (by simp [stillWords])⟩
  have := owned_part (h.still (pl.vm + 128, 40) (.head _)) (off := 32) (k := 8)
    (show 32 + 8 ≤ 40 by decide)
  rwa [BitVec.add_assoc] at this

/-- The opcode index is a part of the words that no opcode changes. -/
theorem index_hits {vm x : Word} (hit : Hits (vm + 160, 8) x) : Hits (vm + 128, 40) x := by
  obtain ⟨o, lt, rfl⟩ := hit.offset
  have := hits_offset (a := vm + 128) (n := 40) (i := 32 + o) (by dsimp only at lt; omega)
  rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc vm] at this

/-- An address outside of these ranges, from the single facts. -/
theorem outside_steps {x : Word} (arg : 8 ≤ (x - (a.sp + word 8)).toNat)
    (index : ¬Hits (pl.vm + 160, 8) x) (token : ¬Hits (pl.vm + 176, 88) x) :
    Outside (stepWords a.sp pl.vm) x := by
  intro r mem
  simp only [stepWords, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact arg
  · exact Nat.le_of_not_lt index
  · exact Nat.le_of_not_lt token

/-- The stores of Step keep the inputs, the stack area and the state of the
Script rule. -/
theorem Holds.between (h : Holds p H a I ctx pl conds room st m) (f : GoFrame p H a g I m m)
    (top : 16 ≤ a.top) (spent : GoSpent H a.sp (stepWords a.sp pl.vm) cost m heap) :
    (∀ x, I x → heap x = m x) ∧ (∀ r ∈ scriptWords pl.vm, ∀ x, Hits r x → heap x = m x) ∧
      GoFrame p H a g I heap heap ∧ Holds p H a I ctx pl conds room st heap := by
  have steps := h.steps
  have spare : ∀ x, I x → Outside (stepWords a.sp pl.vm) x := fun x mem =>
    outside_steps (f.held.off_high (f.off x mem) (by omega))
      (Nat.not_lt.mpr (steps.1.apart x mem))
      (Nat.not_lt.mpr (Nat.le_trans (show 88 ≤ 112 by decide) (steps.2.apart x mem)))
  have same : ∀ x, I x → heap x = m x := fun x mem => spent.kept x (f.safe x mem) (spare x mem)
  have area {o : Word} {n : Nat} (own : GoOwned p H a I o n m)
      (index : Apart (o, n) (pl.vm + 160, 8)) (token : Apart (o, n) (pl.vm + 176, 88)) :
      ∀ x, Hits (o, n) x → heap x = m x := by
    intro x hit
    obtain ⟨i, lt, rfl⟩ := hit.offset
    exact spent.kept _ (own.safe.2 i lt) (outside_steps
      (f.held.off_high (own.off.2 i lt) (by omega)) (index _ hit) (token _ hit))
  have script : ∀ r ∈ scriptWords pl.vm, ∀ x, Hits r x → heap x = m x := by
    have fits := h.engine.read.1
    have gap (off n l k : Nat) (le : off + n ≤ 440) (le' : l + k ≤ 440)
        (away : off + n ≤ l ∨ l + k ≤ off) :
        Apart (pl.vm + BitVec.ofNat 64 off, n) (pl.vm + BitVec.ofNat 64 l, k) := by
      intro x one two
      unfold Hits at one two
      have := x.isLt
      have := pl.vm.isLt
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at one two
      dsimp only at one two
      omega
    intro r mem
    simp only [scriptWords, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · refine area ?_ (gap 128 32 160 8 (by decide) (by decide) (by decide))
        (gap 128 32 176 88 (by decide) (by decide) (by decide))
      have := owned_part (h.still (pl.vm + 128, 40) (.head _)) (off := 0) (k := 32)
        (show 0 + 32 ≤ 40 by decide)
      rwa [word, BitVec.add_zero] at this
    · exact area (h.still (pl.vm + 384, 32) (by simp [stillWords]))
        (gap 384 32 160 8 (by decide) (by decide) (by decide))
        (gap 384 32 176 88 (by decide) (by decide) (by decide))
    · exact area (h.still (pl.vm + 424, 8) (by simp [stillWords]))
        (gap 424 8 160 8 (by decide) (by decide) (by decide))
        (gap 424 8 176 88 (by decide) (by decide) (by decide))
  refine ⟨same, script, (spent.frame f spare).rebase, ?_⟩
  refine h.renew [] (fun x mem => ⟨mem, same x mem⟩)
    (fun r mem => (h.still r mem).after spent.grown) script ?_
    (fun r mem => (h.owned r mem).after spent.grown) (.inl ⟨by simp, by simp, rfl⟩)
    (.inl ⟨by simp, by simp, rfl⟩) (.inl ⟨by simp, by simp, rfl⟩) (.inl ⟨by simp, rfl⟩)
    (.inl ⟨by simp, rfl⟩) (.inl ⟨by simp, by simp, rfl, rfl⟩)
  intro i q at_ _
  have mem := List.mem_of_getElem? at_
  exact area (h.owned q mem)
    (fun x one two => h.clear (pl.vm + 128, 40) (.head _) q mem x (index_hits two) one)
    fun x one two => h.clear (pl.vm + 176, 112) (by simp [stillWords]) q mem x
      (Nat.lt_of_lt_of_le two (show 88 ≤ 112 by decide)) one

end BtcLean.Impl.ISA.Loop
