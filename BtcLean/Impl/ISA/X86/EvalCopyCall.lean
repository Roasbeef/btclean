import BtcLean.Impl.ISA.X86.EvalAfterRead
import BtcLean.Impl.ISA.X86.StackCopy

/-!
  # Pushing an empty item on x86-64

  With MINIMALDATA disabled, a full stack selects the allocation
  branch and passes its current end. For the first OP_0 the position
  is null and the source is an empty data vector.

  Checked claims:
  * The call targets the pinned copy helper and pushes the actual link.
  * The return continuation counts the main items with no alternate items.
  * Up to 1,000 main items pass the limit test.
  * Both stages retain the script pointer in R12.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Copy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open Numeric (handler pushLink)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {f : Flags} {m : Memory}
  {base sp low fs stack fresh : Word}

/-- The relative CALL reaches the linked copy helper at any load bias. -/
theorem copyLocation (bias : Word) :
    bias + coreAMD64EvalScriptBase + 1094 + -0x677e6 = bias + coreAMD64StackCopyBase := by
  rw [BitVec.add_assoc, BitVec.add_assoc]
  rfl

/-- A full stack enters the linked copy helper at the old end iterator.
The call saves the script pointer and pushes the actual return link. -/
theorem callCopyFull {first last : Word} (mapped : Mapped base handler m)
    (top : r 4 = sp) (bp : r 5 = sp + 1840) (depth : sp = low + 136)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable (sp - 8) 8)
    (minimal : (readLE m (sp + 68#64) 4).truncate 32 = 0)
    (ptr : readLE m (sp + 160#64) 8 = stack)
    (src : readLE m (sp + 136#64) 8 = sp + 288#64)
    (read : UserSpan p.readable stack 24) (full : Output.Header m stack first last last)
    (target : (base + -0x677e6).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base handler.size) :
    CheckedArrives p ⟨base + 627, r, f, m, fs⟩ (fun t =>
      t.pc = base + -0x677e6 ∧ t.fsBase = fs ∧ t.regs 4 = low + 128#64 ∧
      t.regs 5 = sp + 1840 ∧ t.regs 3 = stack ∧ t.regs 7 = stack ∧ t.regs 6 = last ∧
      t.regs 2 = sp + 288#64 ∧ t.regs 12 = r 12 ∧
      t.mem = pushLink m low (base + 1017)) := by
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [minimal, ite_eq_left (by decide)]
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, ptr]
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), ?_⟩
  rw [full.2.1, full.2.2, ite_eq_left (by simp)]
  x86_block mapped
  simp only [bp, top, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, ptr, src]
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide), write,
    target, _, .refl, rfl, rfl, ?_, bp, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · simp [put_apply, depth, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      BitVec.reduceNeg, BitVec.reduceAdd]
  · simp only [pushLink, depth, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl

/-- The empty insertion reaches its copy helper with the script
pointer retained in R12 for the next iteration. -/
theorem callCopyWithScript (mapped : Mapped base handler m)
    (top : r 4 = sp) (bp : r 5 = sp + 1840) (depth : sp = low + 136)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable (sp - 8) 8)
    (minimal : (readLE m (sp + 68#64) 4).truncate 32 = 0)
    (ptr : readLE m (sp + 160#64) 8 = stack)
    (src : readLE m (sp + 136#64) 8 = sp + 288#64)
    (read : UserSpan p.readable stack 24) (empty : Output.Header m stack 0 0 0)
    (target : (base + -0x677e6).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base handler.size) :
    CheckedArrives p ⟨base + 627, r, f, m, fs⟩ (fun t =>
      t.pc = base + -0x677e6 ∧ t.fsBase = fs ∧ t.regs 4 = low + 128#64 ∧
      t.regs 5 = sp + 1840 ∧ t.regs 3 = stack ∧ t.regs 7 = stack ∧ t.regs 6 = 0 ∧
      t.regs 2 = sp + 288#64 ∧ t.regs 12 = r 12 ∧
      t.mem = pushLink m low (base + 1017)) :=
  callCopyFull mapped top bp depth access write minimal ptr src read empty target ex

/-- An empty data push with no capacity follows the reallocation branch
and reaches the copy helper with its three concrete arguments. -/
theorem callCopy (mapped : Mapped base handler m)
    (top : r 4 = sp) (bp : r 5 = sp + 1840) (depth : sp = low + 136)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable (sp - 8) 8)
    (minimal : (readLE m (sp + 68#64) 4).truncate 32 = 0)
    (ptr : readLE m (sp + 160#64) 8 = stack)
    (src : readLE m (sp + 136#64) 8 = sp + 288#64)
    (read : UserSpan p.readable stack 24) (empty : Output.Header m stack 0 0 0)
    (target : (base + -0x677e6).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base handler.size) :
    CheckedArrives p ⟨base + 627, r, f, m, fs⟩ (fun t =>
      t.pc = base + -0x677e6 ∧ t.fsBase = fs ∧ t.regs 4 = low + 128#64 ∧
      t.regs 5 = sp + 1840 ∧ t.regs 3 = stack ∧ t.regs 7 = stack ∧ t.regs 6 = 0 ∧
      t.regs 2 = sp + 288#64 ∧ t.mem = pushLink m low (base + 1017)) := by
  obtain ⟨initial, t, path, addr, seg, cur, fp, saved, dst, pos, source, _, out⟩ :=
    callCopyWithScript (fs := fs) (f := f) mapped top bp depth access write minimal ptr src
      read empty target ex
  exact ⟨initial, t, path, addr, seg, cur, fp, saved, dst, pos, source, out⟩

/-- The fast path reasserts that no conditional is inactive. The write
leaves all four bytes unchanged. -/
theorem restoreActive (m : Memory) (a : Word) (active : (readLE m a 4).truncate 32 = -1) :
    storeLE 4 m a 18446744073709551615#64 = m := by
  have eq : (18446744073709551615#64 : Word) = ((readLE m a 4).truncate 32).signExtend 64 := by
    rw [active]
    rfl
  rw [eq]
  funext x
  by_cases small : (x - a).toNat < 4
  · simp only [storeLE, ite_eq_left small]
    have addr : m x = m (a + BitVec.ofNat 64 (x - a).toNat) := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    apply Eq.trans _ addr.symm
    generalize (x - a).toNat = k at small ⊢
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases k <;> interval_cases j <;> simp [readLE, BitVec.getElem_signExtend]
  · simp only [storeLE, ite_eq_right small]

/-- The copy continuation computes the main stack depth and finds two
null alternate iterators. R12 and the active marker remain intact. -/
theorem copiedDepth {n : Nat} {limit : Word} (mapped : Mapped base handler m)
    (top : r 4 = sp) (bp : r 5 = sp + 1840) (saved : r 3 = stack)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1)
    (alt : readLE m (sp + 320#64) 8 = 0)
    (last : readLE m (sp + 328#64) 8 = 0)
    (read : UserSpan p.readable stack 24)
    (header : Output.Header m stack fresh (fresh + BitVec.ofNat 64 (24 * n)) limit)
    (fits : 24 * n < 2 ^ 63)
    (target : (base + -410).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base handler.size) :
    CheckedArrives p ⟨base + 1017, r, f, m, fs⟩ (fun t =>
      t.pc = base + -410 ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 1840 ∧ t.regs 2 = BitVec.ofNat 64 n ∧
      t.regs 13 = 0 ∧ t.regs 15 = 0 ∧ t.regs 12 = r 12) := by
  x86_block mapped
  simp only [bp, saved, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, alt, last]
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide),
    Spend.xSlot read (by decide), ?_⟩
  rw [header.2.1]
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  rw [restoreActive _ _ active]
  x86_block mapped
  simp only [addZero, zeroAdd]
  refine ⟨by simpa using read.field 0 8 (by decide), ?_⟩
  rw [header.1]
  exact ⟨target, _, .refl, rfl, rfl, rfl, top, bp, RV64.Eval.count fresh fits,
    rfl, rfl, rfl⟩

/-- The copy continuation sees a single element and two null
alternate iterators. It keeps R12 and the active marker intact. -/
theorem copiedWithScript (mapped : Mapped base handler m)
    (top : r 4 = sp) (bp : r 5 = sp + 1840) (saved : r 3 = stack)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1)
    (alt : readLE m (sp + 320#64) 8 = 0)
    (last : readLE m (sp + 328#64) 8 = 0)
    (read : UserSpan p.readable stack 24)
    (header : Output.Header m stack fresh (fresh + 24) (fresh + 24))
    (target : (base + -410).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base handler.size) :
    CheckedArrives p ⟨base + 1017, r, f, m, fs⟩ (fun t =>
      t.pc = base + -410 ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 1840 ∧ t.regs 2 = 1 ∧
      t.regs 13 = 0 ∧ t.regs 15 = 0 ∧ t.regs 12 = r 12) := by
  exact copiedDepth (n := 1) mapped top bp saved access write active alt last read header
    (by decide) target ex

/-- The copy continuation sees a single element and two null alternate
stack iterators. It leaves the active conditional marker intact. -/
theorem copied (mapped : Mapped base handler m)
    (top : r 4 = sp) (bp : r 5 = sp + 1840) (saved : r 3 = stack)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1)
    (alt : readLE m (sp + 320#64) 8 = 0)
    (last : readLE m (sp + 328#64) 8 = 0)
    (read : UserSpan p.readable stack 24)
    (header : Output.Header m stack fresh (fresh + 24) (fresh + 24))
    (target : (base + -410).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base handler.size) :
    CheckedArrives p ⟨base + 1017, r, f, m, fs⟩ (fun t =>
      t.pc = base + -410 ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 1840 ∧ t.regs 2 = 1 ∧
      t.regs 13 = 0 ∧ t.regs 15 = 0) := by
  obtain ⟨initial, t, path, addr, seg, out, cur, fp, count, first, last, _⟩ :=
    copiedWithScript (fs := fs) (f := f) mapped top bp saved access write active alt last
      read header target ex
  exact ⟨initial, t, path, addr, seg, out, cur, fp, count, first, last⟩

/-- With an empty alternate stack, at most 1,000 main stack items
pass the limit test without changing the script pointer. -/
theorem copyLimitBounded {n : Nat} (mapped : Mapped base body m)
    (top : r 4 = sp) (bp : r 5 = sp + 1840) (count : r 2 = BitVec.ofNat 64 n)
    (bound : n ≤ 1000)
    (last : r 13 = 0) (first : r 15 = 0)
    (ex : UserSpan p.executable base body.size) :
    CheckedArrives p ⟨base + 684, r, f, m, fs⟩ (fun t =>
      t.pc = base + 723 ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 1840 ∧ t.regs 12 = r 12) := by
  x86_block mapped
  rw [last, first, count, ite_eq_right (by rw [Barrier.above]; simp; omega)]
  exact ⟨(ex.2 723 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, top, bp, rfl⟩

/-- One main item and an empty alternate stack pass the limit
test without changing the script pointer. -/
theorem copyLimitWithScript (mapped : Mapped base body m)
    (top : r 4 = sp) (bp : r 5 = sp + 1840) (count : r 2 = 1)
    (last : r 13 = 0) (first : r 15 = 0)
    (ex : UserSpan p.executable base body.size) :
    CheckedArrives p ⟨base + 684, r, f, m, fs⟩ (fun t =>
      t.pc = base + 723 ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 1840 ∧ t.regs 12 = r 12) := by
  exact copyLimitBounded (n := 1) mapped top bp count (by decide) last first ex

/-- A single main item and an empty alternate stack fall within the
combined limit. The linked comparison reaches the position increment. -/
theorem copyLimit (mapped : Mapped base body m)
    (top : r 4 = sp) (bp : r 5 = sp + 1840) (count : r 2 = 1)
    (last : r 13 = 0) (first : r 15 = 0)
    (ex : UserSpan p.executable base body.size) :
    CheckedArrives p ⟨base + 684, r, f, m, fs⟩ (fun t =>
      t.pc = base + 723 ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 1840) := by
  obtain ⟨initial, t, path, addr, seg, out, cur, fp, _⟩ :=
    copyLimitWithScript (fs := fs) (f := f) mapped top bp count last first ex
  exact ⟨initial, t, path, addr, seg, out, cur, fp⟩

end BtcLean.Impl.ISA.X86.Eval.Copy
