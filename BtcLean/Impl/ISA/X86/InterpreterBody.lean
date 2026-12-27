import BtcLean.Impl.ISA.RV64.EvalLimit
import BtcLean.Impl.ISA.X86.InterpreterPushCode
import BtcLean.Impl.ISA.X86.InterpreterRestack
import BtcLean.Impl.ISA.X86.InterpreterSlice

/-!
  # What the code of a stack opcode can use on x86-64

  Each handler of a stack opcode reads the header of the script stack and
  the headers of its elements. This module names the facts that the code
  needs in one place, so that each piece of code can use the same ones.

  Checked claims:
  * `Stage.body`: every state between two steps provides these facts.
  * `elementCount` and `fewBytes`: the code finds the number of elements and
    tests for a missing operand with the size of the headers in bytes.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The memory that the code of a handler can use. The script stack has
`count` headers and room for `cap` headers. -/
structure Body (p : Permissions) (m : Memory) (sp vec out : Word) (count cap : Nat) : Prop where
  /-- The code is mapped. -/
  linked : Linked p m
  /-- The frame. -/
  room : StackRoom p 65760 1856 0 sp
  /-- The address of the script stack. -/
  vecAt : readLE m (sp + 160#64) 8 = vec
  /-- The header of the stack can be read. -/
  readVec : UserSpan p.readable vec 24
  /-- It can be written. -/
  writeVec : UserSpan p.writable vec 24
  /-- It is not in the frame. -/
  awayVec : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 vec 24
  /-- The start of the outer block. -/
  first : readLE m vec 8 = out
  /-- The end of the last header. -/
  last : readLE m (vec + 8#64) 8 = out + word (24 * count)
  /-- The end of the outer block. -/
  stop : readLE m (vec + 16#64) 8 = out + word (24 * cap)
  /-- The headers fit in the outer block. -/
  fits : count ≤ cap
  /-- The outer block is not larger than one request. -/
  small : cap ≤ 8000512
  /-- The headers can be read. -/
  read : ∀ i j, 0 < j → i + j ≤ cap → UserSpan p.readable (out + word (24 * i)) (24 * j)
  /-- They can be written. -/
  write : ∀ i j, 0 < j → i + j ≤ cap → UserSpan p.writable (out + word (24 * i)) (24 * j)
  /-- They are not in the frame. -/
  away : ∀ i j, 0 < j → i + j ≤ cap →
    DisjointRead (sp - BitVec.ofNat 64 65760) 67616 (out + word (24 * i)) (24 * j)
  /-- They are not in the header of the stack. -/
  apart : ∀ i j, 0 < j → i + j ≤ cap → DisjointRead vec 24 (out + word (24 * i)) (24 * j)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs old out sp vec head : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k j n room cap count : Nat} {last : List UInt8}
  {rows : List StackRow}

/-- A store to the frame does not change a field outside it. -/
theorem foreignField {k n w : Nat} {a v : Word}
    (away : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 a w) (q o : Word)
    (fit : (q + BitVec.ofNat 64 65760).toNat + k ≤ 67616) (fit' : o.toNat + n ≤ w) :
    readLE (storeLE k m (sp + q) v) (a + o) n = readLE m (a + o) n := by
  have gap := away.field o.toNat n fit'
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at gap
  exact StackReads.foreign gap q fit

/-- Neither does it change the first field. -/
theorem foreignFirst {k n w : Nat} {a v : Word}
    (away : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 a w) (q : Word)
    (fit : (q + BitVec.ofNat 64 65760).toNat + k ≤ 67616) (fit' : n ≤ w) :
    readLE (storeLE k m (sp + q) v) a n = readLE m a n := by
  simpa using foreignField (m := m) (v := v) away q 0 fit (by simpa using fit')

/-- A store to a field of one object does not change a field of another. -/
theorem otherField {k n w z : Nat} {a b v : Word} (away : DisjointRead a w b z) (q o : Word)
    (fit : q.toNat + k ≤ w) (fit' : o.toNat + n ≤ z) :
    readLE (storeLE k m (a + q) v) (b + o) n = readLE m (b + o) n := by
  have gap := (away.storeField q.toNat k fit).field o.toNat n fit'
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at gap
  exact gap.read_store m v

/-- Neither does it change the first field of the other object. -/
theorem otherFirst {k n w z : Nat} {a b v : Word} (away : DisjointRead a w b z) (q : Word)
    (fit : q.toNat + k ≤ w) (fit' : n ≤ z) :
    readLE (storeLE k m (a + q) v) b n = readLE m b n := by
  simpa using otherField (m := m) (v := v) away q 0 fit (by simpa using fit')

/-- The frame is not in the header of the stack. -/
theorem Body.frameVec (b : Body p m sp vec out count cap) :
    DisjointRead vec 24 (sp - BitVec.ofNat 64 65760) 67616 :=
  (Apart.of_reads (r := (vec, 24)) b.awayVec).symm.reads

/-- The frame is not in the headers. -/
theorem Body.frameAway (b : Body p m sp vec out count cap) {i j : Nat} (pos : 0 < j)
    (le : i + j ≤ cap) :
    DisjointRead (out + word (24 * i)) (24 * j) (sp - BitVec.ofNat 64 65760) 67616 :=
  (Apart.of_reads (r := (out + word (24 * i), 24 * j)) (b.away i j pos le)).symm.reads

/-- A store to a field of the first object. -/
theorem objectStore {w k : Nat} {a v : Word} {heap : Memory} {rs : List (Word × Nat)}
    (h : Changes ((a, w) :: rs) m heap) (o : Word) (fit : o.toNat + k ≤ w) :
    Changes ((a, w) :: rs) m (storeLE k heap (a + o) v) :=
  h.trans (.store List.mem_cons_self fit (by simp) heap v)

/-- A store to its first field. -/
theorem objectStoreFirst {w k : Nat} {a v : Word} {heap : Memory} {rs : List (Word × Nat)}
    (h : Changes ((a, w) :: rs) m heap) (fit : k ≤ w) :
    Changes ((a, w) :: rs) m (storeLE k heap a v) := by
  simpa using objectStore (v := v) h 0 (by simpa using fit)

/-- A store to the end pointer of the stack. -/
theorem endStore {v : Word} {heap : Memory} {r : Word × Nat} {rs : List (Word × Nat)}
    (h : Changes (r :: (vec + 8#64, 8) :: rs) m heap) :
    Changes (r :: (vec + 8#64, 8) :: rs) m (storeLE 8 heap (vec + 8#64) v) :=
  h.trans (.store (List.mem_cons_of_mem _ List.mem_cons_self) (off := 0) (by decide) (by simp)
    heap v)

/-- A store to the frame, next to one other range. -/
theorem frameStore {k : Nat} {v : Word} {heap : Memory} {x : Word × Nat} {os : List (Word × Nat)}
    (h : Changes (x :: spots sp os) m heap) (o : Word)
    (fit : ∃ r ∈ os, (o - r.1).toNat + k ≤ r.2) :
    Changes (x :: spots sp os) m (storeLE k heap (sp + o) v) := by
  obtain ⟨r, mem, fits⟩ := fit
  exact h.trans ((StackBlock.spotStore mem fits heap v).parts fun q own =>
    ⟨q, List.mem_cons_of_mem _ own, .refl⟩)

/-- A store to the frame, next to two other ranges. -/
theorem frameStoreTwo {k : Nat} {v : Word} {heap : Memory} {x y : Word × Nat}
    {os : List (Word × Nat)} (h : Changes (x :: y :: spots sp os) m heap) (o : Word)
    (fit : ∃ r ∈ os, (o - r.1).toNat + k ≤ r.2) :
    Changes (x :: y :: spots sp os) m (storeLE k heap (sp + o) v) := by
  obtain ⟨r, mem, fits⟩ := fit
  exact h.trans ((StackBlock.spotStore mem fits heap v).parts fun q own =>
    ⟨q, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ own), .refl⟩)

/-- Stores to one object, to the end pointer of the stack and to the frame
change nothing else. -/
macro (name := moveChanges) "move_changes" : tactic => `(tactic| (
  repeat first
    | with_reducible exact Changes.refl
    | with_reducible refine objectStore ?_ _ (by decide)
    | with_reducible refine objectStoreFirst ?_ (by decide)
    | with_reducible refine endStore ?_
    | with_reducible refine frameStore ?_ _ (by decide)
    | with_reducible refine frameStoreTwo ?_ _ (by decide)))

/-- A state between two steps has all facts for the code. -/
theorem Stage.body (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp) :
    Body p m E.sp E.vec out rows.length cap := by
  have mem (some : 0 < cap) : (out, 24 * cap) ∈ stageBlocks old room out cap rows temp := by
    simp [stageBlocks, stackBlocks, blocks_some (ptr := out) (cap := 24 * cap) (by omega)]
  have inner (i j : Nat) (pos : 0 < j) (le : i + j ≤ cap) :
      Part (out + word (24 * i), 24 * j) (out, 24 * cap) := by
    have := h.stack.small
    refine Part.at_ (s := (out, 24 * cap)) (word (24 * i)) (24 * j) ?_
    rw [Counts.value (by omega)]
    dsimp only
    omega
  have own (i j : Nat) (pos : 0 < j) (le : i + j ≤ cap) :
      ∃ b ∈ S :: (stageBlocks old room out cap rows temp ++ mine),
        Part (out + word (24 * i), 24 * j) b :=
    ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (mem (by omega))), inner i j pos le⟩
  have outer (i j : Nat) (pos : 0 < j) (le : i + j ≤ cap) :
      Apart (out + word (24 * i), 24 * j) S :=
    (h.work.away _ (List.mem_append_left _ (mem (by omega)))).mono (inner i j pos le)
  have size (i j : Nat) (le : i + j ≤ cap) : 24 * j < 2 ^ 47 := by
    have := h.stack.small
    omega
  exact ⟨fixed.linked.work fixed.ses h.work, fixed.frame.room fixed.ses (by decide),
    h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells]),
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47),
    span_part fixed.ses.write fixed.inside (by decide : 24 < 2 ^ 47), fixed.apart.reads,
    h.stack.first, h.stack.last, h.stack.stop, h.stack.fits, h.stack.small,
    fun i j pos le => fixed.ses.readable h.work (own i j pos le) (size i j le),
    fun i j pos le => fixed.ses.writable h.work (own i j pos le) (size i j le),
    fun i j pos le => ((outer i j pos le).mono_right fixed.frame.inside).symm.reads,
    fun i j pos le => ((outer i j pos le).mono_right fixed.inside).symm.reads⟩

/-- The end of `k` more headers. -/
theorem end_of (at_ : head = out + word (24 * count)) :
    out + word (24 * (count + k)) = head + word (24 * k) := by
  rw [at_, Nat.mul_add, ← Counts.add, BitVec.add_assoc]

/-- An offset back from there. -/
theorem back_from (at_ : head = out + word (24 * count)) (x : Word) :
    out + (word (24 * (count + k)) + x) = head + (word (24 * k) + x) := by
  rw [← BitVec.add_assoc, end_of at_, BitVec.add_assoc]

/-- The number of elements from the size of the headers in bytes. -/
theorem elementCount (small : count ≤ 8000512) :
    (word (24 * count)).sshiftRight 3 * 12297829382473034411#64 = word count := by
  have := RV64.Eval.count 0#64 (n := count) (by omega)
  rwa [Counts.span] at this

/-- The size of a range from its end and its start. -/
theorem spanBack (a b : Word) : a + (b + -a) = b := by
  rw [BitVec.add_comm b, ← BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self,
    BitVec.zero_add]

/-- The number of elements from the end of `k` headers after `head`. -/
theorem headCount (at_ : head = out + word (24 * count)) (small : count + k ≤ 8000512) :
    (head + (word (24 * k) + -out)).sshiftRight 3 * 12297829382473034411#64 =
      word (count + k) := by
  rw [← elementCount small, at_, BitVec.add_assoc, ← BitVec.add_assoc (word _) (word _),
    Counts.add, spanBack, Nat.mul_add]

/-- The size test for `k + 1` operands. -/
theorem fewBytes (small : count ≤ 8000512) (le : k ≤ 8000512) :
    (decide ((word (24 * count)).toNat < (BitVec.ofNat 64 (24 * k)).toNat) ||
      word (24 * count) == BitVec.ofNat 64 (24 * k)) = decide (count ≤ k) := by
  rw [Counts.value (by omega), Counts.upTo (k := 24 * k) (by omega) (by omega)]
  exact decide_eq_decide.mpr (by omega)

/-- An element with an index below the end can be found from the end. -/
theorem indexInside (small : count ≤ 8000512) (pos : 0 < j) (le : j ≤ count) :
    decide ((word count + (0#64 - word j)).toNat < (word count).toNat) = true := by
  refine decide_eq_true ?_
  have h1 := Counts.value (n := count) (by omega)
  have h2 := Counts.value (n := j) (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_sub, h1, h2]
  simp
  omega

/-- A permitted store does not change the code. -/
theorem Linked.write {a v : Word} (h : Linked p m) (own : UserSpan p.writable a k) :
    Linked p (storeLE k m a v) :=
  h.changes (objectStoreFirst .refl le_rfl) (List.forall_mem_singleton.mpr own)

end BtcLean.Impl.ISA.X86.Interpreter
