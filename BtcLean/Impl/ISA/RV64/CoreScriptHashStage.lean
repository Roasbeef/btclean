import BtcLean.Impl.ISA.Core.StackVector
import BtcLean.Impl.ISA.RV64.CoreScriptHashFixed

/-!
  # The state of VerifyScript between two steps on RV64

  VerifyScript owns the script stack and a copy of it. This module describes
  both together with the local variables and the storage.

  Checked claims:
  * Stores to other slots, calls and storage requests keep the state.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open CoreSpend hiding Linked
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open StackBlock (spots)

/-- The blocks of the two stacks and the temporary blocks `temp`. -/
def verifyBlocks (out : Word) (cap : Nat) (rows : List StackRow) (out' : Word) (cap' : Nat)
    (rows' : List StackRow) (temp : List (Word × Nat)) : List (Word × Nat) :=
  stackBlocks out cap rows ++ (stackBlocks out' cap' rows' ++ temp)

/-- The memory between two steps. The variables `vals` are named by each
step. The stack is at `out` and its copy at `out'`. -/
structure VerifyStage {p : Permissions} (H : Heap (Data p)) (S : Word × Nat)
    (base start : Memory) (R : VerifyCall) (mine : List (Word × Nat)) (k : Nat) (m : Memory)
    (vals : List (Word × Nat × Word)) (out : Word) (cap : Nat) (rows : List StackRow)
    (out' : Word) (cap' : Nat) (rows' : List StackRow) (temp : List (Word × Nat)) : Prop where
  /-- The local variables. -/
  cells : Cells m R.sp vals
  /-- The script stack. -/
  stack : StackVector m (R.sp + 56#64) out cap rows
  /-- The copy of the stack. -/
  copy : StackVector m (R.sp + 80#64) out' cap' rows'
  /-- The headers of the stack are aligned. -/
  even : out.toNat % 8 = 0
  /-- So are the headers of the copy. -/
  copyEven : out'.toNat % 8 = 0
  /-- No element is longer than 520 bytes. -/
  short : ∀ row ∈ rows, row.bytes.length ≤ 520
  /-- The same for the copy. -/
  copyShort : ∀ row ∈ rows', row.bytes.length ≤ 520
  /-- The storage. -/
  work : HeapWork H S base m (verifyBlocks out cap rows out' cap' rows' temp ++ mine) k
  /-- The changes since the entry. -/
  trail : ∃ news, HeapTrail H R.ranges start m news ∧
    ∀ b ∈ verifyBlocks out cap rows out' cap' rows' temp, b ∈ news

/-- The headers of the two stacks. -/
def vectorSlots : List (Word × Nat) := [(56#64, 24), (80#64, 24)]

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {out out' : Word} {R : VerifyCall}
  {mine rest temp more rs os : List (Word × Nat)} {k j cap cap' : Nat}
  {rows rows' : List StackRow} {vals news : List (Word × Nat × Word)}

/-- Fewer requests are needed than the state allows. -/
theorem VerifyStage.fewer
    (h : VerifyStage H S base start R mine (k + j) m vals out cap rows out' cap' rows' temp) :
    VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp :=
  { h with work := h.work.fewer }

/-- Ranges on the shared stack are apart from all blocks. -/
theorem VerifyStage.away
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    {r : Word × Nat} (part : Part r S) :
    ∀ b ∈ verifyBlocks out cap rows out' cap' rows' temp, Apart r b := fun b mem =>
  ((h.work.away b (List.mem_append_left _ mem)).mono_right part).symm

/-- Steps that miss the two headers and the blocks of the elements keep the
state. They may add or remove temporary blocks and rename variables. -/
theorem VerifyStage.after
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start R) (keep : H.Keeps rs m heap)
    (headers : ∀ r ∈ rs, ∀ z ∈ spots R.sp vectorSlots, Apart r z)
    (blocks : ∀ r ∈ rs, ∀ b ∈ stackBlocks out cap rows ++ stackBlocks out' cap' rows', Apart r b)
    (cells : Cells heap R.sp news)
    (work : HeapWork H S base heap (verifyBlocks out cap rows out' cap' rows' more ++ rest) j)
    (trail : ∃ news, HeapTrail H R.ranges start heap news ∧
      ∀ b ∈ verifyBlocks out cap rows out' cap' rows' more, b ∈ news) :
    VerifyStage H S base start R rest j heap news out cap rows out' cap' rows' more := by
  have owned (b : Word × Nat) (mem : b ∈ verifyBlocks out cap rows out' cap' rows' temp) :
      H.Owned m b.1 b.2 := Heap.block_owned (h.work.live b (List.mem_append_left _ mem))
  have slot (o : Word) (fit : (o + 68496#64).toNat + 24 ≤ 69216) : H.Owned m (R.sp + o) 24 :=
    h.work.owned (r := (R.sp + o, 24)) ⟨S, List.mem_cons_self, fixed.slot o 24 fit⟩
  exact ⟨cells,
    h.stack.keeps keep (slot 56#64 (by decide)) (fun b mem => owned b (List.mem_append_left _ mem))
      (fun r mem => headers r mem _ (List.mem_map.mpr ⟨(56#64, 24), by decide, rfl⟩))
      fun r mem b mem' => blocks r mem b (List.mem_append_left _ mem'),
    h.copy.keeps keep (slot 80#64 (by decide))
      (fun b mem => owned b (List.mem_append_right _ (List.mem_append_left _ mem)))
      (fun r mem => headers r mem _ (List.mem_map.mpr ⟨(80#64, 24), by decide, rfl⟩))
      fun r mem b mem' => blocks r mem b (List.mem_append_right _ mem'),
    h.even, h.copyEven, h.short, h.copyShort, work, trail⟩

/-- Steps in the frame and at the status word keep the state. -/
theorem VerifyStage.step
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start R) (keep : H.Keeps rs m heap)
    (gap : ∀ r ∈ rs, ∀ z ∈ spots R.sp vectorSlots, Apart r z)
    (inside : ∀ r ∈ rs, ∃ q ∈ R.ranges, Part r q) (cells : Cells heap R.sp news)
    (work : HeapWork H S base heap (verifyBlocks out cap rows out' cap' rows' temp ++ mine) j) :
    VerifyStage H S base start R mine j heap news out cap rows out' cap' rows' temp := by
  have inner (r : Word × Nat) (mem : r ∈ rs) : Part r S := by
    obtain ⟨q, own, part⟩ := inside r mem
    simp only [VerifyCall.ranges, List.mem_cons, List.not_mem_nil, or_false] at own
    rcases own with rfl | rfl
    · exact part.trans fixed.frame.inside
    · exact part.trans fixed.errInside
  obtain ⟨names, trail, own⟩ := h.trail
  refine h.after fixed keep gap (fun r mem b mem' => h.away (inner r mem) b ?_) cells work
    ⟨names, trail.next keep fun q mem => ?_, own⟩
  · rcases List.mem_append.mp mem' with mem' | mem'
    · exact List.mem_append_left _ mem'
    · exact List.mem_append_right _ (List.mem_append_left _ mem')
  · obtain ⟨r, mem, part⟩ := inside q mem
    exact ⟨r, List.mem_append_left _ mem, part⟩

/-- Stores to other slots of the frame keep the state. -/
theorem VerifyStage.changes
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start R) (keep : Changes (spots R.sp os) m heap)
    (gap : ∀ o ∈ os, ∀ z ∈ vectorSlots, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 68496#64).toNat + o.2 ≤ 69216) (cells : Cells heap R.sp news) :
    VerifyStage H S base start R mine k heap news out cap rows out' cap' rows' temp :=
  h.step fixed (.changes keep (fixed.frame.owned h.work fit)) (spots_apart gap)
    (fun r mem => ⟨R.range, by simp [VerifyCall.ranges], R.slots fit r mem⟩) cells
    (fixed.frame.changes h.work keep fit)

/-- The status word is not a slot. -/
theorem VerifyFixed.errSlots (fixed : VerifyFixed p H lib S base start R)
    (fit : ∀ o ∈ os, (o.1 + 68496#64).toNat + o.2 ≤ 69216) :
    ∀ r ∈ [(R.err, 4)], ∀ z ∈ spots R.sp os, Apart r z :=
  List.forall_mem_singleton.mpr fun z mem => (fixed.errApart.mono (R.slots fit z mem)).symm

/-- A new status keeps the state. -/
theorem VerifyStage.status
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start R) (keep : Changes [(R.err, 4)] m heap)
    (fit : ∀ o ∈ cellSlots vals, (o.1 + 68496#64).toNat + o.2 ≤ 69216) :
    VerifyStage H S base start R mine k heap vals out cap rows out' cap' rows' temp := by
  have own : ∀ r ∈ [(R.err, 4)],
      ∃ q ∈ S :: (verifyBlocks out cap rows out' cap' rows' temp ++ mine), Part r q :=
    List.forall_mem_singleton.mpr ⟨S, List.mem_cons_self, fixed.errInside⟩
  exact h.step fixed (.changes keep fun r mem => h.work.owned (own r mem))
    (fixed.errSlots (by decide))
    (List.forall_mem_singleton.mpr ⟨(R.err, 4), by simp [VerifyCall.ranges], .refl⟩)
    (h.cells.changes keep (fixed.errSlots fit)) (h.work.changes keep own)

end BtcLean.Impl.ISA.RV64.CoreScriptHash
