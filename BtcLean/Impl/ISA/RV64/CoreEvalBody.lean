import BtcLean.Impl.ISA.RV64.CoreEvalAppend
import BtcLean.Impl.ISA.RV64.CoreEvalFailing

/-!
  # What the code of a stack opcode can use on RV64

  The handlers of the stack opcodes read the header of the script stack,
  the headers of the elements, their own frame and one constant.

  Checked claims:
  * `Stage.body`: a state between two steps allows all accesses to these
    objects, and the objects do not overlap.
  * `manyBytes`, `fewBytes` and `indexInside`: the tests for a missing
    operand with the size of the headers in bytes and with the number of
    elements.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The facts that the code of a stack opcode needs. The stack has `count`
elements and a block for `cap` headers at `out`. -/
structure Body (p : Permissions) (m : Memory) (E : EvalCall) (out : Word) (count cap : Nat) :
    Prop where
  /-- The functions of the interpreter are mapped. -/
  linked : Linked p m
  /-- The frame. -/
  room : Room p 65776 1744 0 E.sp
  /-- The header of the stack can be read. -/
  readVec : Span p.readable E.vec 24
  /-- It can be written. -/
  writeVec : Span p.writable E.vec 24
  /-- It is aligned. -/
  evenVec : E.vec.toNat % 8 = 0
  /-- It is not in the frame. -/
  awayVec : DisjointRead (E.sp - BitVec.ofNat 64 65776) 67520 E.vec 24
  /-- The start of the outer block. -/
  first : readLE m E.vec 8 = out
  /-- The end of the last header. -/
  last : readLE m (E.vec + 8#64) 8 = out + word (24 * count)
  /-- The end of the outer block. -/
  stop : readLE m (E.vec + 16#64) 8 = out + word (24 * cap)
  /-- The headers fit in the outer block. -/
  fits : count ≤ cap
  /-- The outer block is not larger than one request. -/
  small : cap ≤ 8000512
  /-- The headers can be read. -/
  read : ∀ i j, 0 < j → i + j ≤ cap → Span p.readable (out + word (24 * i)) (24 * j)
  /-- They can be written. -/
  write : ∀ i j, 0 < j → i + j ≤ cap → Span p.writable (out + word (24 * i)) (24 * j)
  /-- They are aligned. -/
  even : ∀ i, (out + word (24 * i)).toNat % 8 = 0
  /-- They are not in the frame. -/
  away : ∀ i j, 0 < j → i + j ≤ cap →
    DisjointRead (E.sp - BitVec.ofNat 64 65776) 67520 (out + word (24 * i)) (24 * j)
  /-- They are not in the header of the stack. -/
  apart : ∀ i j, 0 < j → i + j ≤ cap → DisjointRead E.vec 24 (out + word (24 * i)) (24 * j)
  /-- The constant for the number of headers. -/
  ratio : readLE m thirdAt 8 = third
  /-- It can be read. -/
  ratioRead : DataAccess p.readable thirdAt 8
  /-- It is not in the headers. -/
  ratioAway : ∀ i j, 0 < j → i + j ≤ cap → DisjointRead (out + word (24 * i)) (24 * j) thirdAt 8
  /-- It is not in the header of the stack. -/
  ratioVec : DisjointRead E.vec 24 thirdAt 8
  /-- It is not in the frame. -/
  ratioFrame : DisjointRead (E.sp - BitVec.ofNat 64 65776) 67520 thirdAt 8
  /-- The start of the alternative stack. -/
  alt : readLE m (E.sp + 336#64) 8 = E.altFirst
  /-- Its end. -/
  altEnd : readLE m (E.sp + 344#64) 8 = E.altLast
  /-- The status pointer is not null. -/
  errSome : E.err ≠ 0
  /-- The status can be written. -/
  errWrite : DataAccess p.writable E.err 4

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cell old out sp vec head : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k j n room cap count : Nat} {last : List UInt8}
  {rows : List StackRow}

/-- A store to the frame does not change a field outside it. -/
theorem foreignField {k n w : Nat} {a v : Word}
    (away : DisjointRead (sp - BitVec.ofNat 64 65776) 67520 a w) (q o : Word)
    (fit : (q + BitVec.ofNat 64 65776).toNat + k ≤ 67520) (fit' : o.toNat + n ≤ w) :
    readLE (storeLE k m (sp + q) v) (a + o) n = readLE m (a + o) n := by
  have gap := away.field o.toNat n fit'
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at gap
  exact X86.StackReads.foreign gap q fit

/-- Neither does it change the first field. -/
theorem foreignFirst {k n w : Nat} {a v : Word}
    (away : DisjointRead (sp - BitVec.ofNat 64 65776) 67520 a w) (q : Word)
    (fit : (q + BitVec.ofNat 64 65776).toNat + k ≤ 67520) (fit' : n ≤ w) :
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

/-- A store to the first field of one object does not change a field of another. -/
theorem firstField {k n w z : Nat} {a b v : Word} (away : DisjointRead a w b z) (o : Word)
    (fit : k ≤ w) (fit' : o.toNat + n ≤ z) :
    readLE (storeLE k m a v) (b + o) n = readLE m (b + o) n := by
  simpa using otherField (m := m) (v := v) away 0 o (by simpa using fit) fit'

/-- Neither does it change the first field. -/
theorem firstFirst {k n w z : Nat} {a b v : Word} (away : DisjointRead a w b z)
    (fit : k ≤ w) (fit' : n ≤ z) : readLE (storeLE k m a v) b n = readLE m b n := by
  simpa using otherField (m := m) (v := v) away 0 0 (by simpa using fit) (by simpa using fit')

/-- The frame is not in the header of the stack. -/
theorem Body.frameVec (b : Body p m E out count cap) :
    DisjointRead E.vec 24 (E.sp - BitVec.ofNat 64 65776) 67520 :=
  (Apart.of_reads (r := (E.vec, 24)) b.awayVec).symm.reads

/-- The frame is not in the headers. -/
theorem Body.frameAway (b : Body p m E out count cap) {i j : Nat} (pos : 0 < j)
    (le : i + j ≤ cap) :
    DisjointRead (out + word (24 * i)) (24 * j) (E.sp - BitVec.ofNat 64 65776) 67520 :=
  (Apart.of_reads (r := (out + word (24 * i), 24 * j)) (b.away i j pos le)).symm.reads

/-- The header of the stack is not in the headers of the elements. -/
theorem Body.vecAway (b : Body p m E out count cap) {i j : Nat} (pos : 0 < j)
    (le : i + j ≤ cap) : DisjointRead (out + word (24 * i)) (24 * j) E.vec 24 :=
  (Apart.of_reads (r := (out + word (24 * i), 24 * j)) (b.apart i j pos le)).symm.reads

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
macro (name := rvMoves) "rv_moves" : tactic => `(tactic| (
  try dsimp only
  repeat first
    | with_reducible exact Changes.refl
    | with_reducible refine objectStore ?_ _ (by decide)
    | with_reducible refine objectStoreFirst ?_ (by decide)
    | with_reducible refine endStore ?_
    | with_reducible refine frameStore ?_ _ (by decide)
    | with_reducible refine frameStoreTwo ?_ _ (by decide)))

/-- A state between two steps has all facts for the code. -/
theorem Stage.body (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp) :
    Body p m E out rows.length cap := by
  have mem (some : 0 < cap) : (out, 24 * cap) ∈ stageBlocks old room out cap rows temp := by
    simp [stageBlocks, stackBlocks, blocks_some (ptr := out) (cap := 24 * cap) (by omega)]
  have inner (i j : Nat) (pos : 0 < j) (le : i + j ≤ cap) :
      Part (out + word (24 * i), 24 * j) (out, 24 * cap) := by
    have := h.stack.small
    refine Part.at_ (s := (out, 24 * cap)) (word (24 * i)) (24 * j) ?_
    rw [X86.Counts.value (by omega)]
    dsimp only
    omega
  have own (i j : Nat) (pos : 0 < j) (le : i + j ≤ cap) :
      ∃ b ∈ S :: (stageBlocks old room out cap rows temp ++ mine),
        Part (out + word (24 * i), 24 * j) b :=
    ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (mem (by omega))), inner i j pos le⟩
  have outer (i j : Nat) (pos : 0 < j) (le : i + j ≤ cap) :
      Apart (out + word (24 * i), 24 * j) S :=
    (h.work.away _ (List.mem_append_left _ (mem (by omega)))).mono (inner i j pos le)
  have even := h.even
  exact ⟨fixed.linked.work fixed.ses h.work, fixed.frame.room fixed.ses,
    span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩,
    span_part fixed.ses.write fixed.inside fixed.ses.gap, fixed.vecEven, fixed.apart.reads,
    h.stack.first, h.stack.last, h.stack.stop, h.stack.fits, h.stack.small,
    fun i j pos le => fixed.ses.readable h.work (own i j pos le),
    fun i j pos le => fixed.ses.writable h.work (own i j pos le),
    fun i => by rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]; omega,
    fun i j pos le => ((outer i j pos le).mono_right fixed.frame.inside).symm.reads,
    fun i j pos le => ((outer i j pos le).mono_right fixed.inside).symm.reads,
    fixed.third.now h.work, fixed.third.read,
    fun i j pos le => (fixed.third.block h.work (List.mem_append_left _ (mem (by omega)))
      (inner i j pos le)).reads,
    (fixed.third.away.mono fixed.inside).reads,
    (fixed.third.away.mono fixed.frame.inside).reads,
    h.cells (336#64, 8, E.altFirst) (by simp [EvalCall.cells]),
    h.cells (344#64, 8, E.altLast) (by simp [EvalCall.cells]), fixed.errSome, err_write fixed⟩

/-- The end of `k` more headers. -/
theorem end_of (at_ : head = out + word (24 * count)) :
    out + word (24 * (count + k)) = head + word (24 * k) := by
  rw [at_, Nat.mul_add, ← X86.Counts.add, BitVec.add_assoc]

/-- An address before the end of `k` more headers. -/
theorem back_from (at_ : head = out + word (24 * count)) (x : Word) :
    out + (word (24 * (count + k)) + x) = head + (word (24 * k) + x) := by
  rw [← BitVec.add_assoc, end_of at_, BitVec.add_assoc]

/-- The number of elements from the size of the headers in bytes. -/
theorem elementCount (small : count ≤ 8000512) :
    (word (24 * count)).sshiftRight 3 * third = word count := by
  have := Eval.count 0#64 (n := count) (by omega)
  rwa [X86.Counts.span] at this

/-- More than `k` headers have more than `24 * k` bytes. -/
theorem manyBytes (small : count ≤ 8000512) (many : k < count) :
    (BitVec.ofNat 64 (24 * k) : Word).toNat < (word (24 * count)).toNat := by
  rw [X86.Counts.value (by omega), BitVec.toNat_ofNat]
  omega

/-- At most `k` headers do not. -/
theorem fewBytes (le : k ≤ 8000512) (few : count ≤ k) :
    ¬(BitVec.ofNat 64 (24 * k) : Word).toNat < (word (24 * count)).toNat := by
  rw [X86.Counts.value (by omega), BitVec.toNat_ofNat]
  omega

/-- An element with an index below the end can be found from the end. -/
theorem indexInside (small : count ≤ 8000512) (pos : 0 < j) (le : j ≤ count) :
    (word count + BitVec.ofNat 64 (2 ^ 64 - j)).toNat < (word count).toNat := by
  rw [BitVec.toNat_add, X86.Counts.value (n := count) (by omega), BitVec.toNat_ofNat]
  omega

/-- A permitted store does not change the code. -/
theorem Linked.write {a v : Word} (h : Linked p m) (own : Span p.writable a k) :
    Linked p (storeLE k m a v) :=
  h.changes (objectStoreFirst .refl le_rfl) (List.forall_mem_singleton.mpr own)

end BtcLean.Impl.ISA.RV64.CoreEval
