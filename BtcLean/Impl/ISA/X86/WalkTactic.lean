import BtcLean.Impl.ISA.X86.CheckedBlock
import BtcLean.Impl.ISA.X86.StackReads
import BtcLean.Impl.ISA.X86.Tactic

/-!
  # Running x86-64 code that stores to its own stack

  A block ends at each store, because the code must still be mapped in
  the new memory. The permission for the store already shows that it
  misses the code. The walk tactic uses this to carry the mapping along
  and settles every access whose offset from the stack pointer is known.

  Checked claims:
  * A permitted store cannot overwrite executable code.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)

variable {p : Permissions} {base a : Word} {img : Array (BitVec 8)} {m : Memory} {k n : Nat}
  {v pc fs : Word} {r : Nat → Word} {f : Flags} {post : State → Prop}

/-- A writable range contains no executable byte. -/
theorem UserSpan.apart {b : Word} (write : UserSpan p.writable a n)
    (text : UserSpan p.executable b k) : DisjointRead a n b k := by
  intro i hi
  by_contra! inside
  have bad := (write.2 _ inside).2
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm a, BitVec.sub_add_cancel] at bad
  exact p.protectedCode _ (text.2 i hi).2 bad

/-- A permitted store leads on with the code still mapped. -/
theorem store_next (code : Mapped base img m) (ex : UserSpan p.executable base img.size)
    (write : UserSpan p.writable a k)
    (next : Mapped base img (storeLE k m a v) →
      CheckedArrives p ⟨pc, r, f, storeLE k m a v, fs⟩ post) :
    UserSpan p.writable a k ∧ CheckedArrives p ⟨pc, r, f, storeLE k m a v, fs⟩ post :=
  ⟨write, next (code.afterStore k v (write.apart ex))⟩

/-- A permitted vector store leads on with the code still mapped. -/
theorem vector_next {b w : Word} (code : Mapped base img m)
    (ex : UserSpan p.executable base img.size) (write : UserSpan p.writable a 16)
    (next : Mapped base img (storeLE 8 (storeLE 8 m a v) b w) →
      CheckedArrives p ⟨pc, r, f, storeLE 8 (storeLE 8 m a v) b w, fs⟩ post)
    (at_ : b = a + 8#64 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]) :
    UserSpan p.writable a 16 ∧
      CheckedArrives p ⟨pc, r, f, storeLE 8 (storeLE 8 m a v) b w, fs⟩ post := by
  have low : UserSpan p.writable a 8 := by simpa using write.field 0 8 (by decide)
  have high : UserSpan p.writable b 8 := at_ ▸ write.field 8 8 (by decide)
  exact ⟨write, next ((code.afterStore 8 v (low.apart ex)).afterStore 8 w (high.apart ex))⟩

/-- An aligned vector store also needs an aligned slot. -/
theorem aligned_next {b w : Word} (code : Mapped base img m)
    (ex : UserSpan p.executable base img.size)
    (slot : UserSpan p.writable a 16 ∧ a.toNat % 16 = 0)
    (next : Mapped base img (storeLE 8 (storeLE 8 m a v) b w) →
      CheckedArrives p ⟨pc, r, f, storeLE 8 (storeLE 8 m a v) b w, fs⟩ post)
    (at_ : b = a + 8#64 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]) :
    UserSpan p.writable a 16 ∧ a.toNat % 16 = 0 ∧
      CheckedArrives p ⟨pc, r, f, storeLE 8 (storeLE 8 m a v) b w, fs⟩ post :=
  have h := vector_next code ex slot.1 next at_
  ⟨h.1, slot.2, h.2⟩

/-- Settle one stack access by comparing offsets. -/
macro "stack_access " room:ident : tactic => `(tactic| first
  | exact StackRoom.store $room _ _ (by decide)
  | exact StackRoom.load $room _ _ (by decide)
  | exact StackRoom.storeTop $room _ (by decide)
  | exact StackRoom.loadTop $room _ (by decide)
  | exact StackRoom.vector $room _ (by decide)
  | exact StackRoom.aligned $room
  | assumption)

/-- Settle an aligned vector store in the same way. -/
macro "stack_vector " room:ident : tactic => `(tactic|
  exact ⟨by stack_access $room, by stack_access $room⟩)

/-- Rewrite addresses to one offset from a base, use the given facts and
let each read of the stack skip the stores already made. -/
macro "x86_norm " "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp (disch := decide) only [$facts,*, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.reduceNeg, BitVec.reduceAdd, BitVec.reduceOfNat, BitVec.reduceOfInt,
    BitVec.ofNat_eq_ofNat, BitVec.zero_add, BitVec.add_zero, StackReads.skip, StackReads.skipTop,
    StackReads.topSkips, StackReads.eight, StackReads.four, StackReads.one])

/-- Run checked blocks up to the next branch, call or listed offset. The
rewrite rules name the registers that hold stack addresses. Each read of
the stack skips the stores already made. -/
macro "x86_walk " code:ident ex:ident room:ident "[" facts:Lean.Parser.Tactic.simpLemma,* "]"
    joins:num* : tactic => `(tactic| repeat
  x86_block $code $joins*
  try x86_norm [$facts,*]
  repeat first
    | with_reducible refine store_next $code $ex (by stack_access $room) fun $code => ?_
    | with_reducible refine vector_next $code $ex (by stack_access $room) fun $code => ?_
    | with_reducible refine aligned_next $code $ex (by stack_vector $room) fun $code => ?_
    | with_reducible refine And.intro (by stack_access $room) ?_)

/-- Run a fixed number of checked blocks. This stops at the head of a loop. -/
macro "x86_steps " count:num code:ident ex:ident room:ident
    "[" facts:Lean.Parser.Tactic.simpLemma,* "]" joins:num* : tactic => `(tactic| iterate $count
  x86_block $code $joins*
  try x86_norm [$facts,*]
  repeat first
    | with_reducible refine store_next $code $ex (by stack_access $room) fun $code => ?_
    | with_reducible refine vector_next $code $ex (by stack_access $room) fun $code => ?_
    | with_reducible refine aligned_next $code $ex (by stack_vector $room) fun $code => ?_
    | with_reducible refine And.intro (by stack_access $room) ?_)

/-- Replace each read of a frame slot by the value stored last, or by a
read of the memory before the listed stores. -/
macro (name := stackReads) "stack_reads" : tactic => `(tactic|
  simp (disch := decide) only [StackReads.skip, StackReads.skipTop, StackReads.topSkips,
    StackReads.eight, StackReads.four, StackReads.one])

/-- Also move reads outside the routine's stack past all stores to it. -/
@[tactic_alt stackReads]
macro (name := stackReadsAway) "stack_reads " "[" away:term,+ "]" : tactic => do
  let far ← away.getElems.mapM fun h => `(Lean.Parser.Tactic.simpLemma| StackReads.foreign $h)
  let top ← away.getElems.mapM fun h => `(Lean.Parser.Tactic.simpLemma| StackReads.foreignTop $h)
  `(tactic| simp (disch := decide) only [StackReads.skip, StackReads.skipTop, StackReads.topSkips,
    StackReads.eight, StackReads.four, StackReads.one, $far,*, $top,*])

/-- Show that a chain of stack stores changes only the stack range that
the given membership names. -/
macro "stack_changes " own:term : tactic => `(tactic| (
  repeat first
    | with_reducible exact Changes.refl
    | with_reducible refine StackReads.changes ?_ $own _ (by decide)
    | with_reducible refine StackReads.changesTop ?_ $own (by decide)))

/-- Show that a chain of stack stores changes only the listed slots. -/
macro (name := spotChanges) "spot_changes" : tactic => `(tactic| (
  repeat first
    | with_reducible exact Changes.refl
    | with_reducible refine StackReads.spot ?_ _ (by decide)
    | with_reducible refine StackReads.spotTop ?_ (by decide)))

end BtcLean.Impl.ISA.X86
