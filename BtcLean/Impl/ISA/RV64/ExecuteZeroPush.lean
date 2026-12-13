import BtcLean.Impl.ISA.RV64.ExecuteZeroEntry

/-!
  # The linked OP_0 push on RV64

  The dispatcher inlines the append. It first increments the main
  stack length, then stores the empty slice into the first slot.
  The slot can hold arbitrary bytes on entry.

  Checked claims:
  * The push sets the length to one and all three slot words to zero.
  * With the barrier disabled the dispatcher returns a nil error.
  * The opcode method forwards the dispatcher result to Step.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt stackStores)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm main ra : Word}

/-- The length store and all three writes to the first item. -/
def pushedZero (m : Memory) (vm main : Word) : Memory :=
  stackStores (storeLE 8 m (vm + 296) 1) main 0 0 0

/-- The inlined push writes one empty slice and increments the
main stack depth. It does not depend on the old slot contents. -/
theorem pushZero (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (safe : DisjointRead vm 440 btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (slot : DisjointRead main 24 btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (write : Span p.writable vm 440) (align : vm.toNat % 8 = 0)
    (items : Span p.writable main 24) (aligned : main.toNat % 8 = 0)
    (engineFlag : DisjointRead vm 440 btcdRV64Barrier 4)
    (slotFlag : DisjointRead main 24 btcdRV64Barrier 4)
    (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (ptr : r 10 = vm) (array : r 6 = main) (len : r 11 = 1) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + 178, r, m⟩ (fun t =>
      t.pc = btcdRV64DispatchOpcodeBase + 228 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.mem = pushedZero m vm main) := by
  rv_block mapped
  simp only [ptr, len, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have image := mapped.afterStore 8 1 (safe.storeField 296 8 (by decide))
  rv_block image
  simp only [len, array, BitVec.reduceMul, BitVec.reduceAdd, BitVec.reduceNeg,
    BitVec.ofNat_eq_ofNat, ← BitVec.add_assoc, BitVec.zero_add, store64]
  refine ⟨Spend.rvSlot items aligned (by decide) (by decide) (by decide), ?_⟩
  have mid := image.afterStore 8 0 (slot.storeField 8 8 (by decide))
  rv_block mid
  refine ⟨Spend.rvSlot items aligned (by decide) (by decide) (by decide), ?_⟩
  have last := mid.afterStore 8 0 (slot.storeField 16 8 (by decide))
  rv_block last
  refine ⟨barrier, ?_⟩
  erw [(slotFlag.storeField 16 8 (by decide)).read_store,
    (slotFlag.storeField 8 8 (by decide)).read_store,
    (engineFlag.storeField 296 8 (by decide)).read_store, disabled]
  rw [ite_eq_left (by decide)]
  rv_block last
  refine ⟨?_, _, .refl, rfl, rfl, rfl, ?_⟩
  · simpa using Spend.rvSlot items aligned (off := 0) (n := 8) (by decide) (by decide) (by decide)
  simp [pushedZero, stackStores, store64]

/-- On the zero path the dispatcher restores the caller stack and
returns a nil error using the saved link. -/
theorem leaveZero (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64DispatchOpcodeBase + 228, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 104 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = 0 ∧ t.regs 11 = 0) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

/-- Only the first item is modified after the length store. -/
theorem pushedZero_framed (m : Memory) (vm main : Word) :
    Framed (storeLE 8 m (vm + 296) 1) (pushedZero m vm main) main 24 := by
  unfold pushedZero stackStores
  exact Framed.write (by decide) (Framed.write (by decide)
    (Framed.write (by decide) (fun _ _ _ => rfl)))

/-- Only the length and first item may change. -/
theorem pushedZero_read {a : Word} {n : Nat}
    (depth : DisjointRead (vm + 296) 8 a n) (item : DisjointRead main 24 a n) (m : Memory) :
    readLE (pushedZero m vm main) a n = readLE m a n :=
  (pushedZero_framed _ _ _ _ _ item).trans (depth.read_store _ _)

/-- The new main stack has one element, the nil slice. -/
theorem pushedZero_fields (m : Memory) (empty : SliceAt m (vm + 288) main 0 1003)
    (away : DisjointRead main 24 vm 440) :
    SliceAt (pushedZero m vm main) (vm + 288) main 1 1003 ∧
      SliceAt (pushedZero m vm main) main 0 0 0 := by
  have data : readLE m (vm + 288) 8 = main := by simpa using empty.1
  have cap : readLE m (vm + 304) 8 = 1003 := by simpa [BitVec.add_assoc] using empty.2.2
  have frame := pushedZero_framed m vm main
  constructor
  · simp only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat,
      frame _ _ (away.field 288 8 (by decide)), frame _ _ (away.field 296 8 (by decide)),
      frame _ _ (away.field 304 8 (by decide))]
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]
    exact ⟨data, trivial, cap⟩
  · simp (disch := decide) only [SliceAt, pushedZero, stackStores, BitVec.reduceAdd,
      BitVec.ofNat_eq_ofNat, DisjointRead.read_field, Scan.read_eight]
    trivial

/-- The opcode method forwards the dispatcher's two error words
unchanged and returns to Step at its saved link. -/
theorem leaveOpcode (mapped : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode m)
    (ex : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64ExecuteOpcodeBase + 690, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 72 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.Execute
