import BtcLean.Impl.ISA.RV64.CoreEvalAppend
import BtcLean.Impl.ISA.RV64.CoreEvalStatic

/-!
  # The answers as new elements on RV64

  Checked claims:
  * `Stage.answerItem`: the insertion does not change a static vector, so
    it can be copied to the stack.
  * `Stage.slotKept`: it does not change a word of the frame above it.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cell old out a ptr : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k n room cap : Nat} {last bytes : List UInt8}
  {rows : List StackRow}

/-- The answer in a register. -/
def answerBit (bit : Bool) : Word := if bit then 1 else 0

/-- The registers that hold the answer and the constant until the end. -/
def answerLeft (bit : Bool) : List (Nat × Word) := [(8, answerBit bit), (20, third)]

/-- The state after the push. The code goes on at `next`. -/
def AnswerDone (E : EvalCall) (next : Word) (bit : Bool) (t : State) : Prop :=
  EvalHold E t.regs ∧ Regs (answerLeft bit) t.regs ∧ t.pc = next

/-- These stores clear the new header and spill the size. -/
theorem answerCleared {x : Word} :
    Changes ((placeAt out n, 24) :: spots E.sp [(120#64, 8)]) m
      (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (placeAt out n) 0#64)
        (placeAt out n + 8#64) 0#64) (placeAt out n + 16#64) 0#64) (E.sp + 120#64) x) :=
  (((Changes.store (off := 0) List.mem_cons_self (by decide) (BitVec.add_zero _).symm _ _).trans
    (.store (off := 8) List.mem_cons_self (by decide) rfl _ _)).trans
    (.store (off := 16) List.mem_cons_self (by decide) rfl _ _)).trans
    (.store (off := 0) (List.mem_cons_of_mem _ (List.mem_singleton_self (E.sp + 120#64, 8)))
      (by decide) (BitVec.add_zero _).symm _ _)

/-- A static vector outlives the insertion. -/
theorem Stage.answerItem (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (v : StaticVector p H S base a ptr bytes) (even : a.toNat % 8 = 0) :
    Item p H S E m out cap a ptr bytes.length bytes := by
  have low : Part (growRange (E.sp - 112#64)) S :=
    (E.slots (os := growSlots) (by decide) _
      (growSlots_spots ▸ List.mem_singleton_self _)).trans fixed.frame.inside
  have clear {r : Word × Nat} (own : H.Owned base r.1 r.2) (away : Apart S r) :
      ∀ q ∈ growRanges (E.sp - 112#64) E.vec out cap, Apart q r := by
    refine List.forall_mem_cons.mpr ⟨away.mono low, List.forall_mem_cons.mpr
      ⟨away.mono fixed.inside, fun b mem => ?_⟩⟩
    exact fun x hit other => h.work.fresh b (List.mem_append_left _
      (by simp [stageBlocks, stackBlocks, mem])) x hit (Heap.Owned.hit (r := r) own other)
  exact ⟨v.now h.work, v.read, even, v.readBytes, fun i lt => h.work.old (v.owned i lt),
    v.awayBytes, fun i lt => h.work.old (v.ownedBytes i lt),
    clear (r := (a, 24)) v.owned v.away, clear (r := (ptr, bytes.length)) v.ownedBytes v.awayBytes⟩

/-- Adding an element does not change this slot of the body. -/
theorem Stage.slotKept {heap : Memory} {o : Word} {i : Nat} {os : List (Word × Nat)}
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (keep : H.Keeps (appendRanges E out cap os) m heap)
    (slot : (o + 65776#64).toNat + i ≤ 67520) (gap : ∀ z ∈ growSlots ++ os, SlotsApart z (o, i)) :
    readLE heap (E.sp + o) i = readLE m (E.sp + o) i := by
  have part := E.slot o i slot
  have inS := part.trans fixed.frame.inside
  refine keep.read (h.work.owned (r := (E.sp + o, i)) ⟨S, List.mem_cons_self, inS⟩)
    (Clear.apart (r := (E.sp + o, i)) ?_)
  rw [appendRanges, growRanges, ← List.singleton_append, ← growSlots_spots]
  intro r mem
  simp only [List.mem_append, List.mem_cons, spots, List.mem_map] at mem
  rcases mem with (⟨z, own, rfl⟩ | rfl | mem) | ⟨z, own, rfl⟩
  · exact (gap z (List.mem_append_left _ own)).spots
  · exact (fixed.apart.mono part).symm
  · exact (h.work.away r (List.mem_append_left _ (by simp [stageBlocks, stackBlocks, mem]))
      ).mono_right inS
  · exact (gap z (List.mem_append_right _ own)).spots

end BtcLean.Impl.ISA.RV64.CoreEval
