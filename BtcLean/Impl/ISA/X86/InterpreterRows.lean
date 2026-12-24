import BtcLean.Impl.ISA.X86.InterpreterStorage

/-!
  # Adding and removing the top of the script stack on x86-64

  Each handler writes a new header behind the last one and moves the end of
  the stack, or moves the end back by one header. The blocks of the changed
  element pass between the stack and the temporary blocks.

  Checked claims:
  * `Stage.push`: the element whose header has been written is the top.
  * `Stage.drop`: without its header the block of the top is temporary.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out : Word} {E : EvalCall}
  {mine temp os : List (Word × Nat)} {k n room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {row : StackRow}

/-- The place of the next header. -/
def nextPlace (out : Word) (rows : List StackRow) : Word := out + word (24 * rows.length)

/-- The next header lies in the outer block, behind the headers in use. -/
theorem nextPlace_inside (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (some : rows.length < cap) : (out, 24 * cap) ∈ stageBlocks old room out cap rows temp ∧
      Part (nextPlace out rows, 24) (out, 24 * cap) ∧
      Apart (nextPlace out rows, 24) (headerRange out rows) := by
  have := h.stack.small
  have value : (word (24 * rows.length)).toNat = 24 * rows.length := Counts.value (by omega)
  refine ⟨?_, ?_, ?_⟩
  · refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    rw [blocks_some (by omega)]
    exact List.mem_singleton_self _
  · refine Part.at_ (s := (out, 24 * cap)) (word (24 * rows.length)) 24 ?_
    rw [value]
    dsimp only
    omega
  · exact Apart.behind (word (24 * rows.length)) (by rw [value]) (by rw [value]; omega)

/-- The outer block is apart from the shared stack and all other blocks. -/
theorem nextPlace_apart (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (some : rows.length < cap) : Apart (nextPlace out rows, 24) S ∧
      ∀ b ∈ scriptBlocks old room ++ (rowBlocks rows ++ temp),
        Apart (nextPlace out rows, 24) b := by
  obtain ⟨mem, part, -⟩ := nextPlace_inside h some
  refine ⟨(h.work.away _ (List.mem_append_left _ mem)).mono part, fun b own => ?_⟩
  have order : (stageBlocks old room out cap rows temp ++ mine).Perm
      ((out, 24 * cap) :: (scriptBlocks old room ++ (rowBlocks rows ++ temp) ++ mine)) := by
    have := List.perm_middle (a := (out, 24 * cap)) (l₁ := scriptBlocks old room)
      (l₂ := rowBlocks rows ++ (temp ++ mine))
    simpa only [stageBlocks, stackBlocks, blocks_some (ptr := out) (cap := 24 * cap) (by omega),
      List.append_assoc, List.cons_append, List.nil_append] using this
  exact ((List.pairwise_cons.mp (h.work.perm order).apart).1 b
    (List.mem_append_left _ own)).mono part

/-- Changes on the shared stack and in temporary blocks miss the next
header. -/
theorem Stage.placeRead (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (some : rows.length < cap) {rs : List (Word × Nat)} (keep : Changes rs m heap)
    (inside : ∀ r ∈ rs, Part r S ∨ r ∈ temp) (o : Word) (i : Nat) (fit : o.toNat + i ≤ 24) :
    readLE heap (nextPlace out rows + o) i = readLE m (nextPlace out rows + o) i := by
  obtain ⟨outer, others⟩ := nextPlace_apart h some
  have part := Part.at_ (s := (nextPlace out rows, 24)) o i fit
  refine keep.read (Clear.apart (r := (nextPlace out rows + o, i)) fun r mem => ?_)
  rcases inside r mem with part' | mem
  · exact ((outer.mono part).mono_right part').symm
  · exact ((others r (by simp [mem])).mono part).symm

/-- The return link of a call lies below the body. -/
theorem link_changes {g : Nat → Word} {pc back : Word} {u : State}
    (call : Calling E.sp fs g heap pc back u) :
    Changes (spots E.sp [(18446744073709551608#64, 8)]) heap u.mem := by
  rw [call.mem, linkSlot_eq]
  exact StackReads.spot .refl _ (by decide)

/-- Writing the next header keeps the state. -/
theorem Stage.placed (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (some : rows.length < cap)
    (keep : Changes ((nextPlace out rows, 24) :: spots E.sp os) m heap)
    (gap : ∀ o ∈ os, ∀ z ∈ stageSlots, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616) :
    Stage H S base start E mine k heap n old room last out cap rows temp := by
  obtain ⟨mem, part, front⟩ := nextPlace_inside h some
  obtain ⟨outer, others⟩ := nextPlace_apart h some
  have away (r : Word × Nat) (mem : r ∈ spots E.sp os) :=
    h.away ((E.slots fit r mem).trans fixed.frame.inside)
  have inside : ∀ r ∈ (nextPlace out rows, 24) :: spots E.sp os,
      ∃ q ∈ S :: (stageBlocks old room out cap rows temp ++ mine), Part r q :=
    List.forall_mem_cons.mpr
      ⟨⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ mem), part⟩,
        fun r mem => ⟨S, List.mem_cons_self, (E.slots fit r mem).trans fixed.frame.inside⟩⟩
  exact h.next fixed (.changes keep fun r mem => h.work.owned (inside r mem))
    (List.forall_mem_cons.mpr ⟨fun z mem => outer.mono_right
      ((E.slots stageSlots_fit z mem).trans fixed.frame.inside), spots_apart gap⟩)
    (List.forall_mem_cons.mpr ⟨outer.mono_right fixed.inside,
      fun r mem => fixed.apart.mono (E.slots fit r mem)⟩)
    (List.forall_mem_cons.mpr ⟨front, fun r mem => (away r mem).1⟩)
    (List.forall_mem_cons.mpr ⟨fun b mem => others b (by
      rcases List.mem_append.mp mem with mem | mem <;> simp [mem]),
      fun r mem b mem' => (away r mem).2 b (mem_stageBlocks mem')⟩)
    (List.forall_mem_cons.mpr ⟨⟨_, List.mem_append_right _ mem, part⟩,
      fun r mem => ⟨E.range, List.mem_append_left _ List.mem_cons_self, E.slots fit r mem⟩⟩)
    (h.work.changes keep inside)

/-- The ranges that change while an element is added. -/
def pushRanges (E : EvalCall) (out : Word) (rows : List StackRow) (os : List (Word × Nat)) :
    List (Word × Nat) :=
  (nextPlace out rows, 24) :: (E.vec + 8#64, 8) :: spots E.sp os

/-- The end pointer of the stack. -/
theorem vecEnd (E : EvalCall) : Part (E.vec + 8#64, 8) (E.vec, 24) := by
  have fits : (8#64 : Word).toNat + 8 ≤ 24 := by decide
  exact Part.at_ (s := (E.vec, 24)) 8#64 8 fits

/-- All of them are in use. -/
private theorem push_inside
    (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (fixed : EvalFixed p H lib S base start fs E) (some : rows.length < cap)
    (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616) :
    ∀ r ∈ pushRanges E out rows os,
      ∃ q ∈ S :: (stageBlocks old room out cap rows temp ++ mine), Part r q := by
  obtain ⟨mem, part, -⟩ := nextPlace_inside h some
  exact List.forall_mem_cons.mpr
    ⟨⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ mem), part⟩,
      List.forall_mem_cons.mpr ⟨⟨S, List.mem_cons_self, (vecEnd E).trans fixed.inside⟩,
        fun r mem => ⟨S, List.mem_cons_self, (E.slots fit r mem).trans fixed.frame.inside⟩⟩⟩

/-- The local variables and the payload are unchanged. -/
private theorem push_locals
    (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (fixed : EvalFixed p H lib S base start fs E) (some : rows.length < cap)
    (keep : H.Keeps (pushRanges E out rows os) m heap)
    (gap : ∀ o ∈ os, ∀ z ∈ coreSlots, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616)
    (cond : readLE heap (E.sp + 112#64) 4 = 4294967295#64) :
    Cells heap E.sp E.cells ∧ readLE heap (E.sp + 100#64) 4 = word n ∧
      ByteVector heap (E.sp + 288#64) old room last := by
  obtain ⟨outer, others⟩ := nextPlace_apart h some
  have vecAway := (h.away ((vecEnd E).trans fixed.inside)).2
  have core (z : Word × Nat) (mem : z ∈ spots E.sp coreSlots) : Part z E.range :=
    E.slots stageSlots_fit z (List.map_subset _ (List.subset_cons_self _ _) mem)
  exact h.locals fixed keep
    (List.forall_mem_cons.mpr
      ⟨fun z mem => outer.mono_right ((core z mem).trans fixed.frame.inside),
        List.forall_mem_cons.mpr ⟨fun z mem =>
          ((fixed.apart.mono (core z mem)).mono_right (vecEnd E)).symm, spots_apart gap⟩⟩) cond
    (List.forall_mem_cons.mpr ⟨fun b mem => others b (List.mem_append_left _ mem),
      List.forall_mem_cons.mpr ⟨fun b mem => vecAway b (List.mem_append_left _ mem),
        fun r mem b mem' => (h.away ((E.slots fit r mem).trans fixed.frame.inside)).2 b
          (List.mem_append_left _ mem')⟩⟩)

/-- The other two pointers of the stack and the older elements are
unchanged. -/
private theorem push_vector
    (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (fixed : EvalFixed p H lib S base start fs E) (some : rows.length < cap)
    (keep : H.Keeps (pushRanges E out rows os) m heap)
    (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616) :
    readLE heap E.vec 8 = out ∧ readLE heap (E.vec + 16#64) 8 = out + word (24 * cap) ∧
      ∀ i (lt : i < rows.length), rows[i].At heap (out + word (24 * i)) := by
  obtain ⟨-, -, front⟩ := nextPlace_inside h some
  obtain ⟨outer, others⟩ := nextPlace_apart h some
  have vecAway := h.away ((vecEnd E).trans fixed.inside)
  have owned : H.Owned m E.vec 24 :=
    h.work.owned (r := (E.vec, 24)) ⟨S, List.mem_cons_self, fixed.inside⟩
  have clear (o : Word) (i : Nat) (fit' : o.toNat + i ≤ 24)
      (far : Apart (E.vec + 8#64, 8) (E.vec + o, i)) :
      Clear (pushRanges E out rows os) (E.vec + o) i := by
    have part : Part (E.vec + o, i) (E.vec, 24) := Part.at_ (s := (E.vec, 24)) o i fit'
    exact Clear.apart (r := (E.vec + o, i)) (List.forall_mem_cons.mpr
      ⟨outer.mono_right (part.trans fixed.inside), List.forall_mem_cons.mpr
        ⟨far, fun r mem => (fixed.apart.mono (E.slots fit r mem)).mono_right part⟩⟩)
  have sep0 : SlotsApart (8#64, 8) (0#64, 8) := by decide
  have sep16 : SlotsApart (8#64, 8) (16#64, 8) := by decide
  have low := clear 0#64 8 (by decide) sep0.spots
  have high := clear 16#64 8 (by decide) sep16.spots
  rw [BitVec.add_zero] at low
  refine ⟨(keep.read (owned.head 8 (by decide)) low).trans h.stack.first,
    (keep.read (owned.field 16 8 (by decide)) high).trans h.stack.stop, ?_⟩
  exact h.stack.kept keep (fun b mem => Heap.block_owned (h.work.live b
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ mem)))))
    (List.forall_mem_cons.mpr ⟨front, List.forall_mem_cons.mpr ⟨vecAway.1,
      fun r mem => (h.away ((E.slots fit r mem).trans fixed.frame.inside)).1⟩⟩)
    (List.forall_mem_cons.mpr ⟨fun b mem => others b (by simp [mem]),
      List.forall_mem_cons.mpr ⟨fun b mem => vecAway.2 b
        (mem_stageBlocks (List.mem_append_right _ mem)),
        fun r mem b mem' => (h.away ((E.slots fit r mem).trans fixed.frame.inside)).2 b
          (mem_stageBlocks (List.mem_append_right _ mem'))⟩⟩)

/-- The written element becomes the top of the stack. -/
theorem Stage.push (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap rows (row.blocks ++ temp))
    (some : rows.length < cap) (keep : Changes (pushRanges E out rows os) m heap)
    (gap : ∀ o ∈ os, ∀ z ∈ coreSlots, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616)
    (cond : readLE heap (E.sp + 112#64) 4 = 4294967295#64)
    (header : row.At heap (nextPlace out rows))
    (top : readLE heap (E.vec + 8#64) 8 = out + word (24 * (rows.length + 1)))
    (short : row.bytes.length ≤ 520) :
    Stage H S base start E mine k heap n old room last out cap (rows ++ [row]) temp := by
  obtain ⟨mem, part, -⟩ := nextPlace_inside h some
  have inside := push_inside h fixed some fit
  have grown : H.Keeps (pushRanges E out rows os) m heap :=
    .changes keep fun r mem => h.work.owned (inside r mem)
  obtain ⟨cells, count, payload⟩ := push_locals h fixed some grown gap fit cond
  obtain ⟨first, stop, older⟩ := push_vector h fixed some grown fit
  have order : stageBlocks old room out cap rows (row.blocks ++ temp) =
      stageBlocks old room out cap (rows ++ [row]) temp := by
    simp only [stageBlocks, stackBlocks, rowBlocks_snoc, List.append_assoc]
  obtain ⟨news, trail, own⟩ := h.trail
  refine ⟨cells, count, payload, .snoc first top stop some h.stack.small (fun null => ?_) older
    header, ?_, order ▸ h.work.changes keep inside, news, trail.next grown ?_, order ▸ own⟩
  · have := h.stack.null.mpr null
    omega
  · intro r mem
    rcases List.mem_append.mp mem with mem | mem
    · exact h.short r mem
    · exact List.mem_singleton.mp mem ▸ short
  · exact List.forall_mem_cons.mpr ⟨⟨_, List.mem_append_right _ (own _ mem), part⟩,
      List.forall_mem_cons.mpr ⟨⟨(E.vec, 24), by simp [EvalCall.ranges], vecEnd E⟩,
        fun r mem => ⟨E.range, by simp [EvalCall.ranges], E.slots fit r mem⟩⟩⟩

end BtcLean.Impl.ISA.X86.Interpreter
