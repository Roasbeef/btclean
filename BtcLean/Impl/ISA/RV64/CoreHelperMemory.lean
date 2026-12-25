import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.RV64.CoreHelperFrame
import BtcLean.Impl.ISA.RV64.CoreStackFrame
import BtcLean.Impl.ISA.ScriptStays
import BtcLean.Impl.ISA.X86.Slots

/-!
  # The memory of RV64 EvalChecksig between two calls

  The record states the storage in use, the script code and the saved words
  of the frame. A step that keeps away from them keeps the record.

  Checked claims:
  * The guard, the caller's registers and the return address have fixed
    slots.
  * The record survives stores to other slots, the frames of callees and
    stores to variables of the caller.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open StackBlock (spots)
open X86 (Slots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap : Memory} {cell data a x : Word} {rs mine : List (Word × Nat)} {k n cap : Nat}
  {E : HelperCall} {code : List UInt8}

/-- What the memory satisfies between two calls of the helper. -/
structure HelperMemory (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (mine : List (Word × Nat)) (k : Nat) (E : HelperCall) (data : Word) (cap : Nat)
    (code : List UInt8) (m : Memory) : Prop where
  /-- The storage in use. -/
  work : HeapWork H S base m (scriptBlocks data cap ++ mine) k
  /-- The script code. -/
  script : HeapScript m (E.sp + 56#64) data cap code
  /-- The caller's registers, its return address and the guard. -/
  saved : Slots m E.sp (helperSaved E.g (readLE base E.cell 8) E.back)

/-- A range that may change while the helper's record stays valid. -/
structure HelperBeside (sp data : Word) (cap : Nat) (r : Word × Nat) : Prop where
  /-- The saved registers. -/
  high : Apart r (sp + 120#64, 120)
  /-- The script object. -/
  object : Apart r (sp + 56#64, 32)
  /-- The script's block. -/
  block : ∀ b ∈ scriptBlocks data cap, Apart r b

/-- The saved words survive steps that miss their slots. -/
theorem HelperMemory.keeps (h : HelperMemory H S base mine k E data cap code m)
    (frame : StackFrame S 65536 240 E.sp) (keep : H.Keeps rs m heap)
    (gap : Clear rs (E.sp + 120#64) 120) :
    Slots heap E.sp (helperSaved E.g (readLE base E.cell 8) E.back) :=
  h.saved.keeps keep (lo := 120) (n := 120)
    (h.work.owned (r := (E.sp + 120#64, 120)) ⟨S, by simp, frame.slot 120 120 (by decide)⟩) gap
    (by simp [helperSaved])

/-- Other slots of the frame are such ranges. -/
theorem HelperMemory.beside (h : HelperMemory H S base mine k E data cap code m)
    (frame : StackFrame S 65536 240 E.sp) (o : Word) (n : Nat)
    (fit : (o + BitVec.ofNat 64 65536).toNat + n ≤ 65536 + 240)
    (high : (120#64 - o).toNat + 120 ≤ 2 ^ 64 ∧ n ≤ (120#64 - o).toNat)
    (object : (56#64 - o).toNat + 32 ≤ 2 ^ 64 ∧ n ≤ (56#64 - o).toNat) :
    HelperBeside E.sp data cap (E.sp + o, n) := by
  have at_ (z : Word) : E.sp + z = E.sp + o + (z - o) := by
    rw [BitVec.add_assoc, BitVec.add_comm o, BitVec.sub_add_cancel]
  refine ⟨?_, ?_, fun b mem => ?_⟩
  · have := Apart.behind (a := E.sp + o) (n := 120) (k := n) (120#64 - o) high.2 (by omega)
    rw [← at_] at this
    exact this.symm
  · have := Apart.behind (a := E.sp + o) (n := 32) (k := n) (56#64 - o) object.2 (by omega)
    rw [← at_] at this
    exact this.symm
  · exact ((h.work.away b (List.mem_append_left _ mem)).mono_right (frame.slot o n fit)).symm

/-- The record survives any step that keeps to such ranges. -/
theorem HelperMemory.after {more : List (Word × Nat)} {j : Nat}
    (h : HelperMemory H S base mine k E data cap code m)
    (frame : StackFrame S 65536 240 E.sp) (keep : H.Keeps rs m heap)
    (gap : ∀ r ∈ rs, HelperBeside E.sp data cap r)
    (work : HeapWork H S base heap (scriptBlocks data cap ++ more) j) :
    HelperMemory H S base more j E data cap code heap :=
  ⟨work, script_keeps h.work h.script (frame.slot 56 32 (by decide))
    (fun b mem => List.mem_append_left _ mem) keep (fun r mem => (gap r mem).object)
      fun r mem => (gap r mem).block,
    h.keeps frame keep (Clear.apart (r := (E.sp + 120#64, 120)) fun r mem => (gap r mem).high)⟩

/-- Stores to other slots of the frame keep the record. -/
theorem HelperMemory.stores {os : List (Word × Nat)}
    (h : HelperMemory H S base mine k E data cap code m)
    (frame : StackFrame S 65536 240 E.sp) (keep : Changes (spots E.sp os) m heap)
    (fit : ∀ o ∈ os, (o.1 + BitVec.ofNat 64 65536).toNat + o.2 ≤ 65536 + 240)
    (high : ∀ o ∈ os, (120#64 - o.1).toNat + 120 ≤ 2 ^ 64 ∧ o.2 ≤ (120#64 - o.1).toNat)
    (object : ∀ o ∈ os, (56#64 - o.1).toNat + 32 ≤ 2 ^ 64 ∧ o.2 ≤ (56#64 - o.1).toNat) :
    HelperMemory H S base mine k E data cap code heap := by
  refine h.after frame (.changes keep (frame.owned h.work fit)) (fun r mem => ?_)
    (frame.changes h.work keep fit)
  obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
  exact h.beside frame o.1 o.2 (fit o own) (high o own) (object o own)

/-- The frame of a callee may change. -/
theorem HelperMemory.below (h : HelperMemory H S base mine k E data cap code m)
    (frame : StackFrame S 65536 240 E.sp) {a : Word} {n : Nat}
    (at_ : a + BitVec.ofNat 64 n = E.sp) (le : n ≤ 65536) : HelperBeside E.sp data cap (a, n) := by
  have eq : a = E.sp + (0#64 - BitVec.ofNat 64 n) := by
    rw [← at_, BitVec.zero_sub, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]
  have fit (o : Word) (j : Nat) (small : o.toNat + j ≤ 2 ^ 63) : Apart (a, n) (E.sp + o, j) :=
    apart_under at_ (by omega) small
  refine ⟨fit _ _ (by decide), fit _ _ (by decide), fun b mem => ?_⟩
  refine ((h.work.away b (List.mem_append_left _ mem)).mono_right (?_ : Part _ _)).symm
  rw [eq]
  refine frame.slot _ _ ?_
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- A store to a variable of the caller moves the start of the session. -/
theorem Session.poke (h : Session p H lib S base cell) (own : H.Owned base a n)
    (write : Span p.writable a n) (gap : Apart (a, n) (guardSlot,
      8)) : Session p H lib S (storeLE n base a x) cell :=
  ⟨h.cover, h.linked.changes storeLE_changes (by simpa using write), h.read, h.write, h.slotRead,
    (storeLE_changes.read (Clear.apart (r := (guardSlot, 8)) (by simpa using gap))).trans
      h.slotValue,
    fun i lt => (Heap.same_store own).1 ▸ h.slotOwned i lt, h.slotAway, h.tls,
    fun i lt => (Heap.same_store own).1 ▸ h.guard i lt, h.away, h.last⟩

/-- The helper's record moves with it. -/
theorem HelperMemory.poke (h : HelperMemory H S base mine k E data cap code m)
    (frame : StackFrame S 65536 240 E.sp) (own : H.Owned base a n) (away : Apart S (a, n))
    (guard : Apart (a, n) (E.cell, 8)) :
    HelperMemory H S (storeLE n base a x) mine k E data cap code (storeLE n m a x) := by
  have own2 : H.Owned m a n := fun i lt => h.work.old (own i lt)
  have side (o : Word) (j : Nat) (fit : (o + BitVec.ofNat 64 65536).toNat + j ≤ 65536 + 240) :
      Apart (a, n) (E.sp + o, j) := away.symm.mono_right (frame.slot o j fit)
  have beside : ∀ r ∈ [(a, n)], HelperBeside E.sp data cap r := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨side _ _ (by decide), side _ _ (by decide), fun b mem =>
      (h.work.foreign own (List.mem_append_left _ mem)).symm⟩
  have value : readLE (storeLE n base a x) E.cell 8 = readLE base E.cell 8 :=
    storeLE_changes.read (Clear.apart (r := (E.cell, 8)) (by simpa using guard))
  have keeps : H.Keeps [(a,
    n)] m (storeLE n m a x) := .changes storeLE_changes (by simpa using own2)
  exact ⟨h.work.poke own, script_keeps h.work h.script (frame.slot 56 32 (by decide))
    (fun b mem => List.mem_append_left _ mem) keeps (fun r mem => (beside r mem).object)
    fun r mem => (beside r mem).block, value ▸ h.keeps frame keeps
      (Clear.apart (r := (E.sp + 120#64, 120)) fun r mem => (beside r mem).high)⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
