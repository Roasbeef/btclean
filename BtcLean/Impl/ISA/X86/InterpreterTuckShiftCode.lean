import BtcLean.Impl.ISA.Restored
import BtcLean.Impl.ISA.X86.InterpreterCopySteps
import BtcLean.Impl.ISA.X86.InterpreterMoveLoop
import BtcLean.Impl.ISA.X86.InterpreterMultiCounts

/-!
  # The moves of OP_TUCK on x86-64

  With room in the outer block the code moves the last two headers up by one
  place. It then writes the header of the copy to the free place. The loop
  saves two registers in the frame and restores them, and one of them takes
  the place of the address of the stack for that time.

  Checked claims:
  * The machine steps from the filled block to the release of the vector in
    the frame.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

private def moveRaw := isa_region coreAMD64EvalScript 8725 267
private def moveCode := moveRaw.val
private def movePart : Slice := ⟨8725, moveCode, _, by decide +kernel, moveRaw.property⟩

variable {p : Permissions} {start m : Memory} {fs sp vec out head b e : Word} {r g : Nat → Word}
  {f : Flags} {count cap n : Nat} {a0 a1 a2 b0 b1 b2 : Word}

/-- Three words in a row. -/
def Three (m : Memory) (a x y z : Word) : Prop :=
  readLE m a 8 = x ∧ readLE m (a + 8#64) 8 = y ∧ readLE m (a + 16#64) 8 = z

/-- The memory while the headers move. The end of the contents of the copy is
in the spill slot. -/
def TuckMemory (sp vec head e : Word) (m : Memory) : Prop :=
  readLE m (sp + 160#64) 8 = vec ∧ readLE m (sp + 56#64) 8 = e ∧
    readLE m (vec + 8#64) 8 = head + 72#64

/-- The ranges that change. -/
def tuckRanges (sp vec head : Word) : List (Word × Nat) :=
  (head, 72) :: (vec + 8#64, 8) :: spots sp [(48#64, 16)]

/-- The registers before the loop. -/
def tuckLoop (r : Nat → Word) (head : Word) : Nat → Word :=
  put (put r 13 1#64) 15 (head + 24#64)

/-- The code moves the top header up by one place and clears its old place. -/
theorem tuckTop (body : Body p m sp vec out (count + 2) cap) (some : count + 2 < cap)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (at_ : head = out + word (24 * count))
    (second : r 14 = head) (size : r 13 = word n) (block : r 1 = b) (h : Three m head a0 a1 a2)
    (h' : Three m (head + 24#64) b0 b1 b2) :
    CheckedArrives p ⟨evalEntry + 8725, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (tuckRanges sp vec head) m heap ∧ TuckMemory sp vec head (b + word n) heap ∧
      Three heap head a0 a1 a2 ∧ Three heap (head + 24#64) 0 0 0 ∧
      Three heap (head + 48#64) b0 b1 b2 ∧ Reached fs sp (tuckLoop r head) 8827 heap t ∧
      t.regs 1 = b ∧ t.regs 7 = vec ∧ t.regs 16 = 0 ∧ t.regs 17 = 0) := by
  have R := body.read count 2 (by decide) (by omega)
  have W := body.write count 3 (by decide) (by omega)
  have F := body.frameAway (i := count) (j := 3) (by decide) (by omega)
  have D := body.away count 3 (by decide) (by omega)
  have V := body.apart count 3 (by decide) (by omega)
  have G : DisjointRead (out + word (24 * count)) (24 * 3) vec 24 :=
    (Apart.of_reads (r := (out + word (24 * count), 24 * 3)) V).symm.reads
  have K := body.frameVec
  obtain ⟨linked, room, vecAt, read, write, away, first, last, -, fits, small, -, -, -, -⟩ := body
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have w8 : UserSpan p.writable (vec + 8#64) 8 := write.field 8 8 (by decide)
  rw [end_of at_] at last
  rw [← at_] at R W F D V G
  simp only [word, Nat.reduceMul] at last R W F D V G
  have R3 : UserSpan p.readable (head + 24#64) 16 := R.field 24 16 (by decide)
  have R5 : UserSpan p.readable (head + 40#64) 8 := R.field 40 8 (by decide)
  have W3 : UserSpan p.writable (head + 24#64) 16 := W.field 24 16 (by decide)
  have W5 : UserSpan p.writable (head + 40#64) 8 := W.field 40 8 (by decide)
  have W6 : UserSpan p.writable (head + 48#64) 16 := W.field 48 16 (by decide)
  have W8 : UserSpan p.writable (head + 64#64) 8 := W.field 64 8 (by decide)
  unfold Three at *
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h' ⊢
  obtain ⟨h0, h1, h2⟩ := h
  obtain ⟨h3, h4, h5⟩ := h'
  refine enterSlice movePart moveCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 7 code ex room [frame, vecAt, second, size, block, last, foreignField away,
    foreignFirst away, foreignField D, foreignFirst D, Counts.distance, h3, h4, h5,
    show decide ((word 24).toInt ≤ 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
  have built : Changes (tuckRanges sp vec head) m (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8
      (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 56#64) (b + word n)) (head + 40#64) 0#64)
      (head + 24#64) 0#64) (head + 32#64) 0#64) (head + 64#64) b2) (head + 48#64) b0)
      (head + 56#64) b1) (vec + 8#64) (head + 72#64)) := by
    unfold tuckRanges
    move_changes
  refine ⟨by dsimp only; decide, _, .refl, _, built, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨by dsimp only; decide, rfl, top, by same_regs [tuckLoop, second]; decide, rfl⟩,
    by simp [put_apply, block], by simp [put_apply], by simp [put_apply], by simp [put_apply]⟩
  all_goals x86_norm [vecAt, otherField G, otherFirst G, otherField V, otherFirst V,
    foreignField D, foreignFirst D, foreignField away, StackReads.beyond F, StackReads.beyondTop F,
    StackReads.beyond K, h0, h1, h2, BitVec.add_zero]

/-- The loop moves the header below it to the cleared place. It has one round. -/
theorem tuckMove (body : Body p start sp vec out (count + 2) cap) (some : count + 2 < cap)
    (linked : Linked p m) (top : r 4 = sp) (at_ : head = out + word (24 * count))
    (frame : g 5 = sp + 1840#64)
    (kept : ∀ j ∈ calleeSaved, r j = tuckLoop g head j) (block : r 1 = b) (stack : r 7 = vec)
    (z0 : r 16 = 0) (z1 : r 17 = 0) (cells : TuckMemory sp vec head e m)
    (h : Three m head a0 a1 a2) (h' : Three m (head + 24#64) 0 0 0)
    (h'' : Three m (head + 48#64) b0 b1 b2) :
    CheckedArrives p ⟨evalEntry + 8827, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (tuckRanges sp vec head) m heap ∧ TuckMemory sp vec head e heap ∧
      Three heap head 0 0 0 ∧ Three heap (head + 24#64) a0 a1 a2 ∧
      Three heap (head + 48#64) b0 b1 b2 ∧
      Reached fs sp (put (put g 13 (g 12)) 15 head) 8945 heap t ∧ t.regs 1 = b) := by
  have R := body.read count 3 (by decide) (by omega)
  have W := body.write count 3 (by decide) (by omega)
  have F := body.frameAway (i := count) (j := 3) (by decide) (by omega)
  have D := body.away count 3 (by decide) (by omega)
  have V := body.apart count 3 (by decide) (by omega)
  have G : DisjointRead (out + word (24 * count)) (24 * 3) vec 24 :=
    (Apart.of_reads (r := (out + word (24 * count), 24 * 3)) V).symm.reads
  obtain ⟨-, room, -, read, write, away, -, -, -, fits, small, -, -, -, -⟩ := body
  rw [← at_] at R W F D V G
  simp only [Nat.reduceMul] at R W F D V G
  have G0 : DisjointRead head 8 (vec + 8#64) 8 := by
    simpa using (G.storeField 0 8 (by decide)).field 8 8 (by decide)
  have R0 : UserSpan p.readable head 16 := by simpa using R.field 0 16 (by decide)
  have R2 : UserSpan p.readable (head + 16#64) 8 := R.field 16 8 (by decide)
  have R3 : UserSpan p.readable (head + 24#64) 8 := R.field 24 8 (by decide)
  have R5 : UserSpan p.readable (head + 40#64) 8 := R.field 40 8 (by decide)
  have W0 : UserSpan p.writable head 16 := by simpa using W.field 0 16 (by decide)
  have W2 : UserSpan p.writable (head + 16#64) 8 := W.field 16 8 (by decide)
  have W3 : UserSpan p.writable (head + 24#64) 16 := W.field 24 16 (by decide)
  have W5 : UserSpan p.writable (head + 40#64) 8 := W.field 40 8 (by decide)
  unfold Three TuckMemory at *
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h' h'' ⊢
  obtain ⟨h0, h1, h2⟩ := h
  obtain ⟨h3, h4, h5⟩ := h'
  obtain ⟨h6, h7, h8⟩ := h''
  obtain ⟨c0, c1, c2⟩ := cells
  split_regs kept tuckLoop
  obtain ⟨q3, q5, q12, q13, q14, q15⟩ := kept
  refine enterSlice movePart moveCode 102 linked rfl (by decide) fun code ex => ?_
  x86_steps 10 code ex room [q3, q5, q12, q13, q14, q15, frame, block, stack, z0, z1,
    foreignField D, foreignFirst D, StackReads.beyond F, StackReads.beyondTop F, h0, h1, h2, h3, h4,
    h5, beq_self_eq_true, ↓reduceIte] 220
  generalize built : storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8
    (storeLE 8 (storeLE 8 m (sp + 160#64) b) (sp + 48#64) (g 3)) head 0#64) (head + 8#64) 0#64)
    (head + 16#64) 0#64) (head + 24#64) a0) (head + 32#64) a1) (head + 40#64) a2)
    (sp + 160#64) vec = heap
  have wide : Changes ((head, 72) :: (vec + 8#64, 8) :: spots sp [(48#64, 16), (160#64, 8)]) m
      heap := by
    rw [← built]
    move_changes
  have cells : readLE heap (sp + 160#64) 8 = vec ∧ readLE heap (sp + 56#64) 8 = e ∧
      readLE heap (vec + 8#64) 8 = head + 72#64 := by
    rw [← built]
    refine ⟨?_, ?_, ?_⟩ <;> x86_norm [c0, c1, c2, StackReads.beyond F, StackReads.beyondTop F,
      otherField G, G0.read_store, foreignField away]
  refine ⟨by dsimp only; decide, _, .refl, heap, ?_, cells, ?_, ?_, ?_, ?_, ?_⟩
  · refine Changes.restored (a := sp + 160#64) (wide.mono fun r mem => ?_) (cells.1.trans c0.symm)
    simp only [tuckRanges, spots, List.map_cons, List.map_nil, List.mem_cons] at mem ⊢
    tauto
  · rw [← built]
    refine ⟨?_, ?_, ?_⟩ <;> x86_norm [foreignField D, foreignFirst D]
  · rw [← built]
    refine ⟨?_, ?_, ?_⟩ <;> x86_norm [foreignField D, foreignFirst D]
  · rw [← built]
    refine ⟨?_, ?_, ?_⟩ <;> x86_norm [foreignField D, foreignFirst D, h6, h7, h8]
  · exact ⟨by dsimp only; decide, rfl, top, by same_regs [q3, q5, q12, q13, q14, q15], rfl⟩
  · simp [put_apply]

/-- The code writes the header of the copy to the free place. -/
theorem tuckPlace (body : Body p start sp vec out (count + 2) cap) (some : count + 2 < cap)
    (linked : Linked p m) (top : r 4 = sp) (at_ : head = out + word (24 * count))
    (frame : r 5 = sp + 1840#64) (second : r 14 = head) (stop : r 3 = e) (block : r 1 = b)
    (cells : TuckMemory sp vec head e m) (h : Three m head 0 0 0) :
    CheckedArrives p ⟨evalEntry + 8945, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes [(head, 24)] m heap ∧ Three heap head b e e ∧
      t.pc = evalEntry + 6161 ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧ t.regs 12 = r 12 ∧
      t.fsBase = fs ∧ t.mem = heap) := by
  have R := body.read count 3 (by decide) (by omega)
  have W := body.write count 3 (by decide) (by omega)
  have D := body.away count 3 (by decide) (by omega)
  obtain ⟨-, room, -, read, write, away, -, -, -, fits, small, -, -, -, -⟩ := body
  rw [← at_] at R W D
  simp only [Nat.reduceMul] at R W D
  have R0 : UserSpan p.readable head 8 := by simpa using R.field 0 8 (by decide)
  have R2 : UserSpan p.readable (head + 16#64) 8 := R.field 16 8 (by decide)
  have W0 : UserSpan p.writable head 8 := by simpa using W.field 0 8 (by decide)
  have W1 : UserSpan p.writable (head + 8#64) 8 := W.field 8 8 (by decide)
  have W2 : UserSpan p.writable (head + 16#64) 8 := W.field 16 8 (by decide)
  unfold Three TuckMemory at *
  obtain ⟨h0, h1, h2⟩ := h
  obtain ⟨c0, c1, c2⟩ := cells
  refine enterSlice movePart moveCode 220 linked rfl (by decide) fun code ex => ?_
  x86_steps 4 code ex room [frame, second, stop, block, foreignField D, foreignFirst D, h0, h1, h2,
    c1, beq_self_eq_true, ↓reduceIte]
  have built : Changes [(head, 24)] m (storeLE 8 (storeLE 8 (storeLE 8 m head b)
      (head + 16#64) e) (head + 8#64) e) := by
    move_changes
  refine ⟨by dsimp only; decide, _, .refl, _, built, ⟨?_, ?_, ?_⟩, by dsimp only; decide, top,
    by simp [put_apply, frame], by simp [put_apply], rfl, rfl⟩ <;> x86_norm [BitVec.add_zero]

/-- What the moves leave behind. -/
def Tucked (fs sp vec head b e x12 : Word) (a0 a1 a2 b0 b1 b2 : Word) (m : Memory) (t : State) :
    Prop :=
  Changes (tuckRanges sp vec head) m t.mem ∧ Three t.mem head b e e ∧
    Three t.mem (head + 24#64) a0 a1 a2 ∧ Three t.mem (head + 48#64) b0 b1 b2 ∧
    readLE t.mem (vec + 8#64) 8 = head + 72#64 ∧ t.pc = evalEntry + 6161 ∧ t.regs 4 = sp ∧
    t.regs 5 = sp + 1840#64 ∧ t.regs 12 = x12 ∧ t.fsBase = fs

/-- The new header does not change the words after it. -/
theorem headKeep {heap : Memory} (keep : Changes [(head, 24)] m heap) (o : Word)
    (gap : SlotsApart (0#64, 24) (o, 8)) : readLE heap (head + o) 8 = readLE m (head + o) 8 := by
  refine keep.read (Clear.apart (r := (head + o, 8)) (List.forall_mem_singleton.mpr ?_))
  simpa using gap.spots (sp := head)

/-- The three parts together. -/
theorem tuckShift (body : Body p m sp vec out (count + 2) cap) (some : count + 2 < cap)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (at_ : head = out + word (24 * count))
    (second : r 14 = head) (size : r 13 = word n) (stop : r 3 = b + word n) (block : r 1 = b)
    (h : Three m head a0 a1 a2) (h' : Three m (head + 24#64) b0 b1 b2) :
    CheckedArrives p ⟨evalEntry + 8725, r, f, m, fs⟩
      (Tucked fs sp vec head b (b + word n) (r 12) a0 a1 a2 b0 b1 b2 m) := by
  have V := body.apart count 3 (by decide) (by omega)
  have G : DisjointRead (out + word (24 * count)) (24 * 3) vec 24 :=
    (Apart.of_reads (r := (out + word (24 * count), 24 * 3)) V).symm.reads
  have K := body.frameAway (i := count) (j := 3) (by decide) (by omega)
  rw [← at_] at G
  simp only [Nat.reduceMul] at G
  refine (tuckTop body some top frame at_ second size block h h').andThen ?_
  rintro ⟨pc1, r1, f1, m1, fs1⟩ path1 ⟨heap1, keep1, cells1, x1, y1, z1, site1, q1, q7, q16, q17⟩
  obtain ⟨pcE, tls, top1, kept1, memE⟩ := site1
  dsimp only at *
  subst pcE tls memE
  have linked1 := body.linked.trace path1
  refine (tuckMove body some linked1 top1 at_ frame kept1 q1 q7 q16 q17 cells1 x1 y1 z1).andThen ?_
  rintro ⟨pc2, r2, f2, m2, fs2⟩ path2 ⟨heap2, keep2, cells2, x2, y2, z2, site2, w1⟩
  obtain ⟨pcE, tls, top2, kept2, memE⟩ := site2
  dsimp only at *
  subst pcE tls memE
  have linked2 := linked1.trace path2
  split_regs kept2 calleeSaved
  obtain ⟨w3, w5, w12, w13, w14, w15⟩ := kept2
  obtain ⟨user, t, path3, heap3, keep3, x3, pc3, top3, frame3, script3, tls3, memE⟩ :=
    tuckPlace (f := f2) (fs := fs2) body some linked2 top2 at_ (w5.trans frame) (w14.trans second)
      (w3.trans stop) w1 cells2 x2
  subst memE
  have far := headKeep keep3
  have G' : DisjointRead head 24 (vec + 8#64) 8 := by
    simpa using (G.storeField 0 24 (by decide)).field 8 8 (by decide)
  refine ⟨user, t, path3, ?_, x3, ?_, ?_, ?_, pc3, top3, frame3, script3.trans w12, tls3⟩
  · refine (keep1.trans keep2).trans (keep3.parts (List.forall_mem_singleton.mpr
      ⟨(head, 72), List.mem_cons_self, .head (by decide)⟩))
  · obtain ⟨y20, y21, y22⟩ := y2
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at y21 y22
    refine ⟨(far _ (by decide)).trans y20, ?_, ?_⟩ <;>
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    · exact (far _ (by decide)).trans y21
    · exact (far _ (by decide)).trans y22
  · obtain ⟨z20, z21, z22⟩ := z2
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at z21 z22
    refine ⟨(far _ (by decide)).trans z20, ?_, ?_⟩ <;>
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    · exact (far _ (by decide)).trans z21
    · exact (far _ (by decide)).trans z22
  · exact (keep3.read (Clear.single G')).trans cells2.2.2

end BtcLean.Impl.ISA.X86.Interpreter
