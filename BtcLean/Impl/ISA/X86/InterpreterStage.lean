import BtcLean.Impl.ISA.Core.StackVector
import BtcLean.Impl.ISA.X86.CheckSigStorage
import BtcLean.Impl.ISA.X86.InterpreterFixed

/-!
  # The memory of EvalScript between two steps on x86-64

  Between two opcodes the frame holds the constant local variables, the
  opcode count and the last payload. The script stack has its current
  rows. This state survives stores to scratch slots and storage calls.

  Checked claims:
  * `Stage.after`: steps that miss the slots, the header of the stack and
    the blocks of the payload and the elements keep the state.
  * So does a store to other slots of the frame or to the status word.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

/-- The blocks that belong to EvalScript: the payload, the script stack and
the temporary blocks `temp`. -/
def stageBlocks (old : Word) (room : Nat) (out : Word) (cap : Nat) (rows : List StackRow)
    (temp : List (Word × Nat)) : List (Word × Nat) :=
  scriptBlocks old room ++ (stackBlocks out cap rows ++ temp)

/-- The memory between two steps. The payload vector has `room` bytes at
`old`. The script stack has room for `cap` headers at `out`. -/
structure Stage {p : Permissions} (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (E : EvalCall) (mine : List (Word × Nat)) (k : Nat) (m : Memory) (count : Nat)
    (old : Word) (room : Nat) (last : List UInt8) (out : Word) (cap : Nat)
    (rows : List StackRow) (temp : List (Word × Nat)) : Prop where
  /-- The constant local variables. -/
  cells : Cells m E.sp E.cells
  /-- The number of counted opcodes. -/
  count : readLE m (E.sp + 100#64) 4 = word count
  /-- The last payload. -/
  payload : ByteVector m (E.sp + 288#64) old room last
  /-- The script stack. -/
  stack : StackVector m E.vec out cap rows
  /-- No element is longer than 520 bytes. -/
  short : ∀ row ∈ rows, row.bytes.length ≤ 520
  /-- The storage. -/
  work : HeapWork H S base m (stageBlocks old room out cap rows temp ++ mine) k
  /-- The changes since the entry. -/
  trail : ∃ news, HeapTrail H E.ranges start m news ∧
    ∀ b ∈ stageBlocks old room out cap rows temp, b ∈ news

/-- The slots that no handler changes before the state is restored. -/
def coreSlots : List (Word × Nat) :=
  [(66#64, 2), (68#64, 4), (72#64, 24), (96#64, 4), (104#64, 8), (120#64, 48), (168#64, 4),
    (320#64, 24), (1784#64, 8), (1800#64, 56), (100#64, 4), (288#64, 24), (184#64, 8)]

/-- The slots that hold the state. The first one says which conditional is
false. The push handler uses it for a moment. -/
def stageSlots : List (Word × Nat) := (112#64, 4) :: coreSlots

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out : Word} {E : EvalCall}
  {mine rest temp more rs os : List (Word × Nat)} {k j n room cap : Nat} {last : List UInt8}
  {rows : List StackRow}

/-- Every slot of the frame is in the range of the function. -/
theorem EvalCall.slot (E : EvalCall) (o : Word) (n : Nat)
    (fit : (o + 65760#64).toNat + n ≤ 67616) : Part (E.sp + o, n) E.range := by
  have := Part.at_ (s := E.range) (o + 65760#64) n fit
  rwa [show E.range.1 + (o + 65760#64) = E.sp + o by
    change E.sp - 65760#64 + (o + 65760#64) = E.sp + o
    rw [BitVec.add_comm o, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this

/-- So is every list of slots. -/
theorem EvalCall.slots (E : EvalCall)
    (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616) :
    ∀ q ∈ spots E.sp os, Part q E.range := by
  intro q mem
  obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
  exact E.slot o.1 o.2 (fit o own)

/-- The constant variables lie in the slots of the state. -/
private theorem cells_slots : ∀ v ∈ E.cells, v = (112#64, 4, E.closed) ∨
    ∃ z ∈ coreSlots, (v.1 - z.1).toNat + v.2.1 ≤ z.2 := by
  simp only [EvalCall.cells, List.forall_mem_cons, true_or, true_and]
  simp only [List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact .inr (by decide)

/-- Fewer requests are needed than the state allows. -/
theorem Stage.fewer (h : Stage H S base start E mine (k + j) m n old room last out cap rows temp) :
    Stage H S base start E mine k m n old room last out cap rows temp :=
  { h with work := h.work.fewer }

/-- The same for any smaller number. -/
theorem Stage.less {i : Nat} (h : Stage H S base start E mine i m n old room last out cap rows temp)
    (le : k ≤ i) : Stage H S base start E mine k m n old room last out cap rows temp := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  exact h.fewer

/-- The slots of the state are part of the shared stack. -/
theorem stageSlots_fit : ∀ o ∈ stageSlots, (o.1 + 65760#64).toNat + o.2 ≤ 67616 := by
  decide

/-- The local variables and the payload survive steps that miss their slots. -/
theorem Stage.locals (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (fixed : EvalFixed p H lib S base start fs E) (keep : H.Keeps rs m heap)
    (slots : ∀ r ∈ rs, ∀ z ∈ spots E.sp coreSlots, Apart r z)
    (cond : readLE heap (E.sp + 112#64) 4 = E.closed)
    (blocks : ∀ r ∈ rs, ∀ b ∈ scriptBlocks old room, Apart r b) :
    Cells heap E.sp E.cells ∧ readLE heap (E.sp + 100#64) 4 = word n ∧
      ByteVector heap (E.sp + 288#64) old room last := by
  have slotOwned (o : Word) (n : Nat) (fit : (o + 65760#64).toNat + n ≤ 67616) :
      H.Owned m (E.sp + o) n :=
    h.work.owned (r := (E.sp + o, n)) ⟨S, List.mem_cons_self, fixed.frame.slot o n fit⟩
  refine ⟨fun v mem => ?_,
    (keep.read (slotOwned 100#64 4 (by decide)) (Clear.apart (r := (E.sp + 100#64, 4))
      fun r mem => slots r mem _ (List.mem_map.mpr ⟨(100#64, 4), by decide, rfl⟩))).trans h.count,
    h.payload.keeps keep (slotOwned 288#64 24 (by decide))
      (fun b mem => Heap.block_owned (h.work.live b (by simp [stageBlocks, mem])))
      (fun r mem => slots r mem _ (List.mem_map.mpr ⟨(288#64, 24), by decide, rfl⟩)) blocks⟩
  rcases cells_slots v mem with rfl | ⟨z, own, fits⟩
  · exact cond
  have part : Part (E.sp + v.1, v.2.1) (E.sp + z.1, z.2) := .offsets fits
  refine (keep.read ?_ (Clear.apart (r := (E.sp + v.1, v.2.1)) fun r mem' =>
    (slots r mem' (E.sp + z.1, z.2) (List.mem_map.mpr ⟨z, own, rfl⟩)).mono_right part)).trans
      (h.cells v mem)
  exact h.work.owned (r := (E.sp + v.1, v.2.1)) ⟨S, List.mem_cons_self,
    part.trans (fixed.frame.slot z.1 z.2 (stageSlots_fit z (List.mem_cons_of_mem _ own)))⟩

/-- Steps that miss the slots, the headers and the blocks of the payload
and of the elements keep the state. They may add or remove temporary
blocks. -/
theorem Stage.after (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (fixed : EvalFixed p H lib S base start fs E) (keep : H.Keeps rs m heap)
    (slots : ∀ r ∈ rs, ∀ z ∈ spots E.sp stageSlots, Apart r z)
    (header : ∀ r ∈ rs, Apart r (E.vec, 24))
    (front : ∀ r ∈ rs, Apart r (headerRange out rows))
    (blocks : ∀ r ∈ rs, ∀ b ∈ scriptBlocks old room ++ rowBlocks rows, Apart r b)
    (work : HeapWork H S base heap (stageBlocks old room out cap rows more ++ rest) j)
    (trail : ∃ news, HeapTrail H E.ranges start heap news ∧
      ∀ b ∈ stageBlocks old room out cap rows more, b ∈ news) :
    Stage H S base start E rest j heap n old room last out cap rows more := by
  have owned (b : Word × Nat) (mem : b ∈ stageBlocks old room out cap rows temp) :
      H.Owned m b.1 b.2 := Heap.block_owned (h.work.live b (List.mem_append_left _ mem))
  have cond : readLE heap (E.sp + 112#64) 4 = E.closed := by
    refine (keep.read ?_ (Clear.apart (r := (E.sp + 112#64, 4)) fun r mem =>
      slots r mem _ (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩))).trans
        (h.cells (112#64, 4, E.closed) (by simp [EvalCall.cells]))
    exact h.work.owned (r := (E.sp + 112#64, 4))
      ⟨S, List.mem_cons_self, fixed.frame.slot 112#64 4 (by decide)⟩
  obtain ⟨cells, count, payload⟩ := h.locals fixed keep
    (fun r mem z mem' => slots r mem z (List.mem_cons_of_mem _ mem')) cond
    fun r mem b mem' => blocks r mem b (List.mem_append_left _ mem')
  exact ⟨cells, count, payload,
    h.stack.after keep (h.work.owned (r := (E.vec, 24)) ⟨S, List.mem_cons_self, fixed.inside⟩)
      (fun b mem => owned b (List.mem_append_right _ (List.mem_append_left _ mem))) header front
      (fun r mem b mem' => blocks r mem b (List.mem_append_right _ mem')),
    h.short, work, trail⟩

/-- Stores may also change temporary blocks and the unused part of the outer
block. -/
theorem Stage.next (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (fixed : EvalFixed p H lib S base start fs E) (keep : H.Keeps rs m heap)
    (slots : ∀ r ∈ rs, ∀ z ∈ spots E.sp stageSlots, Apart r z)
    (header : ∀ r ∈ rs, Apart r (E.vec, 24))
    (front : ∀ r ∈ rs, Apart r (headerRange out rows))
    (blocks : ∀ r ∈ rs, ∀ b ∈ scriptBlocks old room ++ rowBlocks rows, Apart r b)
    (bound : ∀ r ∈ rs, ∃ q ∈ E.ranges ++ stageBlocks old room out cap rows temp, Part r q)
    (work : HeapWork H S base heap (stageBlocks old room out cap rows temp ++ mine) j) :
    Stage H S base start E mine j heap n old room last out cap rows temp := by
  obtain ⟨news, trail, own⟩ := h.trail
  refine h.after fixed keep slots header front blocks work
    ⟨news, trail.next keep fun q mem => ?_, own⟩
  obtain ⟨r, mem, part⟩ := bound q mem
  rcases List.mem_append.mp mem with mem | mem
  · exact ⟨r, List.mem_append_left _ mem, part⟩
  · exact ⟨r, List.mem_append_right _ (own r mem), part⟩

/-- Ranges on the shared stack are apart from all blocks. -/
theorem Stage.away (h : Stage H S base start E mine k m n old room last out cap rows temp)
    {r : Word × Nat} (part : Part r S) : Apart r (headerRange out rows) ∧
      ∀ b ∈ stageBlocks old room out cap rows temp, Apart r b := by
  have gap (b : Word × Nat) (mem : b ∈ stageBlocks old room out cap rows temp) : Apart r b :=
    ((h.work.away b (List.mem_append_left _ mem)).mono_right part).symm
  exact ⟨h.stack.apartFront fun b mem =>
    gap b (List.mem_append_right _ (List.mem_append_left _ mem)), gap⟩

/-- The payload and the elements own blocks of the state. -/
theorem mem_stageBlocks {b : Word × Nat} (mem : b ∈ scriptBlocks old room ++ rowBlocks rows) :
    b ∈ stageBlocks old room out cap rows temp := by
  rcases List.mem_append.mp mem with mem | mem
  · exact List.mem_append_left _ mem
  · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ mem))

/-- Other steps in the frame keep the state. -/
theorem Stage.step (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (fixed : EvalFixed p H lib S base start fs E) (keep : H.Keeps (spots E.sp os) m heap)
    (gap : ∀ o ∈ os, ∀ z ∈ stageSlots, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616)
    (work : HeapWork H S base heap (stageBlocks old room out cap rows temp ++ mine) j) :
    Stage H S base start E mine j heap n old room last out cap rows temp := by
  have inner := E.slots fit
  have away (r : Word × Nat) (mem : r ∈ spots E.sp os) :=
    h.away ((inner r mem).trans fixed.frame.inside)
  exact h.next fixed keep (spots_apart gap) (fun r mem => fixed.apart.mono (inner r mem))
    (fun r mem => (away r mem).1)
    (fun r mem b mem' => (away r mem).2 b (mem_stageBlocks mem'))
    (fun r mem => ⟨E.range, List.mem_append_left _ List.mem_cons_self, inner r mem⟩) work

/-- Stores to other slots of the frame keep the state. -/
theorem Stage.changes (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (fixed : EvalFixed p H lib S base start fs E) (keep : Changes (spots E.sp os) m heap)
    (gap : ∀ o ∈ os, ∀ z ∈ stageSlots, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616) :
    Stage H S base start E mine k heap n old room last out cap rows temp :=
  h.step fixed (.changes keep (fixed.frame.owned h.work fit)) gap fit
    (fixed.frame.changes h.work keep fit)

/-- A new status keeps the state. -/
theorem Stage.status (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (fixed : EvalFixed p H lib S base start fs E) (keep : Changes [(E.err, 4)] m heap) :
    Stage H S base start E mine k heap n old room last out cap rows temp := by
  have own : ∀ r ∈ [(E.err, 4)], ∃ q ∈ S :: (stageBlocks old room out cap rows temp ++ mine),
      Part r q := List.forall_mem_singleton.mpr ⟨S, List.mem_cons_self, fixed.errInside⟩
  have away := h.away fixed.errInside
  exact h.next fixed (.changes keep fun r mem => h.work.owned (own r mem))
    (List.forall_mem_singleton.mpr fun z mem =>
      (fixed.errApart.mono (E.slots stageSlots_fit z mem)).symm)
    (List.forall_mem_singleton.mpr fixed.errVec.symm) (List.forall_mem_singleton.mpr away.1)
    (List.forall_mem_singleton.mpr fun b mem => away.2 b (mem_stageBlocks mem))
    (List.forall_mem_singleton.mpr ⟨(E.err, 4), by simp [EvalCall.ranges], .refl⟩)
    (h.work.changes keep own)

end BtcLean.Impl.ISA.X86.Interpreter
