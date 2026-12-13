import BtcLean.Impl.ISA.RV64.ExecuteCheckEntry

/-!
  # Removing the sole item with RV64 nipN

  PopBool uses nipN with index zero. On a one-element stack,
  the method reads all three words from the first slice and
  decrements the length. It does not move or copy payload bytes.

  Checked claims:
  * The zero index passes the bounds checks at depth one.
  * The callee returns the first slice, a nil error and depth zero.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {sp vm ra main value len cap : Word}

/-- The nipN guard checks the caller stack pointer less eight.
The method saves its link in the 136-byte frame. -/
theorem nipEntry
    (mapped : Mapped btcdRV64NipNBase btcdRV64NipN m)
    (ex : TextAccess p btcdRV64NipNBase btcdRV64NipN.size)
    (safe : DisjointRead sp 136 btcdRV64NipNBase btcdRV64NipN.size)
    (write : Span p.writable sp 136) (align : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 136) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat) :
    CheckedArrives p ⟨btcdRV64NipNBase, r, m⟩ (fun t =>
      t.pc = btcdRV64NipNBase + 38 ∧ t.regs 2 = sp ∧
      t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧
      t.mem = storeLE 8 m (sp + 0#64) (r 1)) := by
  rv_block mapped
  refine ⟨guard, ?_⟩
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  rw [ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have image := mapped.afterStore 8 (r 1) (safe.storeField 0 8 (by decide))
  rv_block image
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  rw [store64_twice]
  exact ⟨_, .refl, rfl, BitVec.add_zero _, rfl, rfl, rfl, rfl⟩

/-- The live stack header supplies depth one. Index zero passes
both the nonnegative and signed upper bound tests. -/
theorem nipIndex (mapped : Mapped btcdRV64NipNBase btcdRV64NipN m)
    (ex : TextAccess p btcdRV64NipNBase btcdRV64NipN.size)
    (read : Span p.readable vm 24) (align : vm.toNat % 8 = 0)
    (ptr : r 10 = vm) (zero : r 11 = 0) (one : readLE m (vm + 8) 8 = 1) :
    CheckedArrives p ⟨btcdRV64NipNBase + 38, r, m⟩ (fun t =>
      t.pc = btcdRV64NipNBase + 120 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = vm ∧ t.regs 11 = 0 ∧ t.regs 12 = 1 ∧ t.mem = m) := by
  rv_block mapped
  rw [ptr, zero]
  refine ⟨?_, ?_⟩
  · simpa using Spend.rvSlot read align (off := 0) (n := 1) (by decide) (by decide) (by decide)
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rw [ptr, one]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  exact ⟨_, .refl, rfl, rfl, rfl, ptr, zero, rfl, rfl⟩

/-- The sole slice is loaded from the first array element.
The callee takes the index-zero branch and sets depth zero. -/
theorem nipLoad (mapped : Mapped btcdRV64NipNBase btcdRV64NipN m)
    (ex : TextAccess p btcdRV64NipNBase btcdRV64NipN.size)
    (read : Span p.readable vm 24) (align : vm.toNat % 8 = 0)
    (write : DataAccess p.writable (vm + 8) 8)
    (data : Span p.readable main 24) (aligned : main.toNat % 8 = 0)
    (ptr : r 10 = vm) (zero : r 11 = 0) (one : r 12 = 1)
    (basePtr : readLE m vm 8 = main) (elem : SliceAt m main value len cap) :
    CheckedArrives p ⟨btcdRV64NipNBase + 120, r, m⟩ (fun t =>
      t.pc = btcdRV64NipNBase + 174 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 16 = value ∧ t.regs 17 = len ∧ t.regs 15 = cap ∧
      t.mem = storeLE 8 m (vm + 8) 0) := by
  have first : readLE m main 8 = value := by simpa using elem.1
  rv_block mapped
  rw [zero, one, ite_eq_right (by decide)]
  rv_block mapped
  have index : 1#64 - ((0#64).truncate 32).signExtend 64 = 1#64 := by decide
  simp only [ptr, basePtr, index, BitVec.ofNat_eq_ofNat, BitVec.reduceMul, BitVec.reduceAdd,
    BitVec.reduceNeg, ← BitVec.add_assoc, BitVec.zero_add]
  refine ⟨?_, ?_, ?_⟩
  · simpa using Spend.rvSlot read align (off := 0) (n := 8) (by decide) (by decide) (by decide)
  · simpa using Spend.rvSlot data aligned (off := 0) (n := 8) (by decide) (by decide) (by decide)
  iterate 2 refine ⟨Spend.rvSlot data aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped
  rw [ptr, one]
  exact ⟨write, _, .refl, rfl, rfl, rfl, first, elem.2.1, elem.2.2, rfl⟩

/-- After decrementing the stack depth the callee returns the loaded
slice and a nil error at its saved link. -/
theorem leaveNip (mapped : Mapped btcdRV64NipNBase btcdRV64NipN m)
    (ex : TextAccess p btcdRV64NipNBase btcdRV64NipN.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64NipNBase + 174, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 136 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = r 16 ∧ t.regs 11 = r 17 ∧ t.regs 12 = r 15 ∧
      t.regs 13 = 0 ∧ t.regs 14 = 0) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64NipNBase btcdRV64NipN.size) :=
    Need.some.mpr ex
  rv_block mapped
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

/-- A zero-index nip on a sole item leaves depth zero and the
callee link in its stack slot. -/
def nipped (m : Memory) (sp vm ra : Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 0) ra) (vm + 8) 0

/-- The linked nipN call at depth one returns the entire original
top slice with a nil error and decrements the length to zero. -/
theorem nipOne (mapped : Mapped btcdRV64NipNBase btcdRV64NipN m)
    (ex : TextAccess p btcdRV64NipNBase btcdRV64NipN.size)
    (safe : DisjointRead sp 136 btcdRV64NipNBase btcdRV64NipN.size)
    (write : Span p.writable sp 136) (aligned : sp.toNat % 8 = 0)
    (link : DataAccess p.readable sp 8) (stack : r 2 = sp + 136)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat)
    (read : Span p.readable vm 24) (align : vm.toNat % 8 = 0)
    (update : DataAccess p.writable (vm + 8) 8)
    (data : Span p.readable main 24) (first : main.toNat % 8 = 0)
    (apart : DisjointRead sp 136 vm 24) (slot : DisjointRead sp 136 main 24)
    (ptr : r 10 = vm) (zero : r 11 = 0) (even : r 1 &&& ~~~1 = r 1)
    (basePtr : readLE m vm 8 = main) (depth : readLE m (vm + 8) 8 = 1)
    (elem : SliceAt m main value len cap) :
    Returns p ⟨btcdRV64NipNBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = nipped m sp vm (r 1) ∧
      t.regs 10 = value ∧ t.regs 11 = len ∧ t.regs 12 = cap ∧ t.regs 13 = 0 ∧ t.regs 14 = 0) := by
  obtain ⟨⟨pc, a, out⟩, entry, ready, top, g, addr, idx, same⟩ :=
    nipEntry mapped ex safe write aligned stack guard room
  dsimp only at ready top g addr idx same
  subst pc out
  have image := entry.mapped mapped ex.2
  have saved : Framed m (storeLE 8 m (sp + 0#64) (r 1)) sp 136 :=
    Framed.write (by decide) (fun _ _ _ => rfl)
  have header := (saved _ _ (apart.field 8 8 (by decide))).trans depth
  have array := (saved _ _ (show DisjointRead sp 136 vm 8 by
    simpa using apart.field 0 8 (by decide))).trans basePtr
  have item : SliceAt (storeLE 8 m (sp + 0#64) (r 1)) main value len cap := by
    have keep (off : Word) (fits : off.toNat + 8 ≤ 24) :=
      saved (main + off) 8 (by simpa using slot.field off.toNat 8 fits)
    simp (disch := decide) only [SliceAt, keep]
    exact elem
  obtain ⟨⟨pc, b, out⟩, test, start, rsp, tg, receiver, index, one, mem⟩ :=
    nipIndex image ex read align (addr.trans ptr) (idx.trans zero) header
  dsimp only at start rsp tg receiver index one mem
  subst pc out
  obtain ⟨⟨pc, c, out⟩, take, endPC, sp', g', val, size, capacity, same⟩ :=
    nipLoad image ex read align update data first receiver index one array item
  dsimp only at endPC sp' g' val size capacity same
  subst pc out
  have ret : readLE (nipped m sp vm (r 1)) sp 8 = r 1 := by
    have safeLink : DisjointRead (vm + 8) 8 sp 8 := by
      simpa using (apart.flip.storeField 8 8 (by decide)).field 0 8 (by decide)
    unfold nipped
    rw [safeLink.read_store]
    simpa using Scan.read_eight m sp (r 1)
  obtain ⟨before, t, tail, decoded, last, dest, back, goroutine, mem, data', len', cap', ok⟩ :=
    leaveNip (take.mapped image ex.2) ex (sp'.trans (rsp.trans top)) ret even link
  exact ⟨before, t, entry.trans (test.trans (take.trans tail)), decoded, last, dest,
    back.trans stack.symm, goroutine.trans (g'.trans (tg.trans g)), mem, data'.trans val,
    len'.trans size, cap'.trans capacity, ok⟩

end BtcLean.Impl.ISA.RV64.Execute
