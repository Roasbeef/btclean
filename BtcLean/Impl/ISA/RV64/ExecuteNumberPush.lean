import BtcLean.Impl.ISA.RV64.ExecuteNumberBytes

/-!
  # Appending the first positive Script number on RV64

  The main stack already has room for 1003 items. The linked
  PushInt path writes the length and capacity before publishing
  the pointer with the write barrier off.

  Checked claims:
  * The first append skips growth and writes one slice.
  * The depth is one, the item has length one and capacity nine,
    and the method restores its link.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp vm main ra buf : Word}

/-- The stack capacity from NewEngine accepts one item without
invoking growslice. The selected slot is the first in the array. -/
theorem numberRoom (mapped : Mapped btcdRV64PushIntBase btcdRV64PushInt m)
    (ex : TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (ptr : r 10 = vm + 288) (empty : SliceAt m (vm + 288) main 0 1003) :
    CheckedArrives p ⟨btcdRV64PushIntBase + 90, r, m⟩ (fun t =>
      t.pc = btcdRV64PushIntBase + 174 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 9 = main ∧ t.regs 10 = vm + 288 ∧ t.regs 11 = 1 ∧
      t.regs 5 = r 5 ∧ t.regs 6 = r 6 ∧ t.regs 7 = r 7 ∧ t.mem = m) := by
  have data : readLE m (vm + 288) 8 = main := by simpa using empty.1
  have len : readLE m (vm + 296) 8 = 0 := by simpa [BitVec.add_assoc] using empty.2.1
  have cap : readLE m (vm + 304) 8 = 1003 := by simpa [BitVec.add_assoc] using empty.2.2
  rv_block mapped
  simp only [BitVec.ofNat_eq_ofNat] at len cap data
  simp only [ptr, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, data, len, cap]
  iterate 3 refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, ptr, rfl, rfl, rfl, rfl, rfl⟩

/-- The length store and all three writes to the first item. -/
def pushedNumber (m : Memory) (vm main buf : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (vm + 296) 1) (main + 8) 1)
    (main + 16) 9) (main + 0) buf

/-- The inlined push writes one number slice and increments the
main stack depth. It does not depend on the old slot contents. -/
theorem pushNumber (mapped : Mapped btcdRV64PushIntBase btcdRV64PushInt m)
    (ex : TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size)
    (safe : DisjointRead vm 440 btcdRV64PushIntBase btcdRV64PushInt.size)
    (slot : DisjointRead main 24 btcdRV64PushIntBase btcdRV64PushInt.size)
    (write : Span p.writable vm 440) (align : vm.toNat % 8 = 0)
    (items : Span p.writable main 24) (aligned : main.toNat % 8 = 0)
    (engineFlag : DisjointRead vm 440 btcdRV64Barrier 4)
    (slotFlag : DisjointRead main 24 btcdRV64Barrier 4)
    (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (ptr : r 10 = vm + 288) (array : r 9 = main) (len : r 11 = 1)
    (data : r 5 = buf) (size : r 6 = 1) (cap : r 7 = 9) :
    CheckedArrives p ⟨btcdRV64PushIntBase + 174, r, m⟩ (fun t =>
      t.pc = btcdRV64PushIntBase + 226 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.mem = pushedNumber m vm main buf) := by
  rv_block mapped
  simp only [ptr, len, BitVec.add_assoc, BitVec.reduceAdd, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have image := mapped.afterStore 8 1 (safe.storeField 296 8 (by decide))
  rv_block image
  simp only [len, array, size, BitVec.reduceMul, BitVec.reduceAdd, BitVec.reduceNeg,
    BitVec.ofNat_eq_ofNat, ← BitVec.add_assoc, BitVec.zero_add, store64]
  refine ⟨Spend.rvSlot items aligned (by decide) (by decide) (by decide), ?_⟩
  have mid := image.afterStore 8 1 (slot.storeField 8 8 (by decide))
  rv_block mid
  rw [cap]
  refine ⟨Spend.rvSlot items aligned (by decide) (by decide) (by decide), ?_⟩
  have last := mid.afterStore 8 9 (slot.storeField 16 8 (by decide))
  rv_block last
  refine ⟨barrier, ?_⟩
  erw [(slotFlag.storeField 16 8 (by decide)).read_store,
    (slotFlag.storeField 8 8 (by decide)).read_store,
    (engineFlag.storeField 296 8 (by decide)).read_store, disabled]
  rw [ite_eq_left (by decide)]
  rv_block last
  refine ⟨?_, _, .refl, rfl, rfl, rfl, ?_⟩
  · simpa using Spend.rvSlot items aligned (off := 0) (n := 8) (by decide) (by decide) (by decide)
  simp [pushedNumber, store64, data]

/-- The epilogue restores the dispatcher link and stack pointer. -/
theorem leavePushInt (mapped : Mapped btcdRV64PushIntBase btcdRV64PushInt m)
    (ex : TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64PushIntBase + 226, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 120 ∧ t.regs 27 = r 27 ∧ t.mem = m) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

/-- Only the first item is modified after the length store. -/
theorem pushedNumber_framed (m : Memory) (vm main buf : Word) :
    Framed (storeLE 8 m (vm + 296) 1) (pushedNumber m vm main buf) main 24 := by
  unfold pushedNumber
  exact Framed.write (by decide) (Framed.write (by decide)
    (Framed.write (by decide) (fun _ _ _ => rfl)))

/-- Only the length and first item may change. -/
theorem pushedNumber_read {a : Word} {n : Nat}
    (depth : DisjointRead (vm + 296) 8 a n) (item : DisjointRead main 24 a n) (m : Memory) :
    readLE (pushedNumber m vm main buf) a n = readLE m a n :=
  (pushedNumber_framed _ _ _ _ _ _ item).trans (depth.read_store _ _)

/-- The new main stack has one element, the encoded number. -/
theorem pushedNumber_fields (m : Memory) (buf : Word) (empty : SliceAt m (vm + 288) main 0 1003)
    (away : DisjointRead main 24 vm 440) :
    SliceAt (pushedNumber m vm main buf) (vm + 288) main 1 1003 ∧
      SliceAt (pushedNumber m vm main buf) main buf 1 9 := by
  have data : readLE m (vm + 288) 8 = main := by simpa using empty.1
  have cap : readLE m (vm + 304) 8 = 1003 := by simpa [BitVec.add_assoc] using empty.2.2
  have frame := pushedNumber_framed m vm main buf
  constructor
  · simp only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat,
      frame _ _ (away.field 288 8 (by decide)), frame _ _ (away.field 296 8 (by decide)),
      frame _ _ (away.field 304 8 (by decide))]
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]
    exact ⟨data, trivial, cap⟩
  · simp (disch := decide) only [SliceAt, pushedNumber,
      BitVec.ofNat_eq_ofNat, DisjointRead.read_field, Scan.read_eight]
    trivial

end BtcLean.Impl.ISA.RV64.Execute
