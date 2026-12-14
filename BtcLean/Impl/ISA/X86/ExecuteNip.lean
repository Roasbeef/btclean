import BtcLean.Impl.ISA.X86.ExecuteCheckEntry
import BtcLean.Impl.ISA.X86.ExecuteStackSlot

/-!
  # Removing the top item on x86-64

  The zero index names the last slice in the array.
  The fast path reads its three words and reduces the stack length.
  The slice itself remains intact.

  Checked claims:
  * The bounds checks succeed at index zero for depths 1 through 1000.
  * The linked nipN method returns the slice, a nil error and a
    stack one item shorter, without a runtime call.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm fs main buf len cap : Word}
  {f : Flags} {d : Nat}

open BtcLean.Impl.ISA.Tokenizer (word)


private theorem zeroPlus (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The zero index passes both depth tests when the depth is
positive and at most 1000. -/
theorem nipEntryWith {caller : Word} (mapped : Mapped btcdAMD64NipNBase btcdAMD64NipN m)
    (ex : UserSpan p.executable btcdAMD64NipNBase btcdAMD64NipN.size)
    (safe : DisjointRead sp 440 btcdAMD64NipNBase btcdAMD64NipN.size)
    (write : UserSpan p.writable sp 440) (read : UserSpan p.readable vm 440)
    (apart : DisjointRead sp 440 vm 440)
    (top : r 4 = sp + 288) (base : r 5 = caller)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 280).toNat)
    (ptr : r 0 = vm + 288) (idx : r 3 = 0)
    (one : readLE m (vm + 296) 8 = word (d + 1)) (bound : d < 1000) :
    CheckedArrives p ⟨btcdAMD64NipNBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NipNBase + 137 ∧ t.regs 4 = sp + 152 ∧ t.regs 5 = sp + 280 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = vm + 288 ∧ t.regs 3 = word (d + 1) ∧ t.regs 2 = 0 ∧ t.regs 6 = word (d + 1) ∧
      t.mem = storeLE 8 m (sp + 280) caller) := by
  have initial : Framed m m sp 440 := fun _ _ _ => rfl
  x86_block mapped
  simp only [zeroPlus, top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, base, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  x86_execute_store mapped safe write
  rename_i image written
  simp only [zeroPlus, ptr, idx, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block image
  simp only [zeroPlus, ptr, idx, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  have signed : ((word d).truncate 32).toInt = d := by
    rw [word, BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide), ← BitVec.ofInt_natCast,
      BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  have low (x : BitVec 32) : ((x.zeroExtend 64).truncate 32) = x := by
    simp [BitVec.zeroExtend, BitVec.truncate]
  have prev : word (d + 1) + -1 = word d := by
    rw [word, BitVec.ofNat_add, BitVec.add_assoc]
    exact BitVec.add_zero _
  erw [written _ _ (apart.field 296 8 (by decide)), one]
  simp only [prev, low, signed]
  rw [ite_eq_left (by
    rw [decide_eq_true_eq, show ((0 : Word).truncate 32).toInt = 0 by decide]
    omega)]
  x86_block image
  simp only [zeroPlus, idx, BitVec.reduceAdd]
  rw [show BitVec.signExtend 64 (BitVec.truncate 32 (0 : Word)) = 0 by decide,
    show ∀ x : Word, x - 0 = x from fun x => BitVec.sub_zero x, prev]
  rw [ite_eq_right (by
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    have h : (word (d + 1)).toNat = d + 1 := by
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have l : (word d).toNat = d := by
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rintro (lt | eq)
    · omega
    · have := congrArg BitVec.toNat eq
      omega)]
  refine ⟨?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ptr, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

/-- For the PopBool caller the checked entry saves its original frame pointer. -/
theorem nipEntryAt (mapped : Mapped btcdAMD64NipNBase btcdAMD64NipN m)
    (ex : UserSpan p.executable btcdAMD64NipNBase btcdAMD64NipN.size)
    (safe : DisjointRead sp 440 btcdAMD64NipNBase btcdAMD64NipN.size)
    (write : UserSpan p.writable sp 440) (read : UserSpan p.readable vm 440)
    (apart : DisjointRead sp 440 vm 440)
    (top : r 4 = sp + 288) (base : r 5 = sp + 312)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 280).toNat)
    (ptr : r 0 = vm + 288) (idx : r 3 = 0)
    (one : readLE m (vm + 296) 8 = word (d + 1)) (bound : d < 1000) :
    CheckedArrives p ⟨btcdAMD64NipNBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NipNBase + 137 ∧ t.regs 4 = sp + 152 ∧ t.regs 5 = sp + 280 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = vm + 288 ∧ t.regs 3 = word (d + 1) ∧ t.regs 2 = 0 ∧ t.regs 6 = word (d + 1) ∧
      t.mem = storeLE 8 m (sp + 280) (sp + 312)) := by
  exact nipEntryWith mapped ex safe write read apart top base guard room ptr idx one bound

/-- The zero index passes both depth tests for a header of length
one. The receiver and first slot are ready for the slice loads. -/
theorem nipEntry (mapped : Mapped btcdAMD64NipNBase btcdAMD64NipN m)
    (ex : UserSpan p.executable btcdAMD64NipNBase btcdAMD64NipN.size)
    (safe : DisjointRead sp 440 btcdAMD64NipNBase btcdAMD64NipN.size)
    (write : UserSpan p.writable sp 440) (read : UserSpan p.readable vm 440)
    (apart : DisjointRead sp 440 vm 440)
    (top : r 4 = sp + 288) (base : r 5 = sp + 312)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 280).toNat)
    (ptr : r 0 = vm + 288) (idx : r 3 = 0) (one : readLE m (vm + 296) 8 = 1) :
    CheckedArrives p ⟨btcdAMD64NipNBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NipNBase + 137 ∧ t.regs 4 = sp + 152 ∧ t.regs 5 = sp + 280 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = vm + 288 ∧ t.regs 3 = 1 ∧ t.regs 2 = 0 ∧ t.regs 6 = 1 ∧
      t.mem = storeLE 8 m (sp + 280) (sp + 312)) := by
  exact nipEntryAt (d := 0) mapped ex safe write read apart top base guard room ptr idx
    one (by decide)

/-- At index zero the method reads the last slice and decrements
the depth in the main stack header. -/
theorem nipTopAt (mapped : Mapped btcdAMD64NipNBase btcdAMD64NipN m)
    (ex : UserSpan p.executable btcdAMD64NipNBase btcdAMD64NipN.size)
    (safe : DisjointRead vm 440 btcdAMD64NipNBase btcdAMD64NipN.size)
    (read : UserSpan p.readable vm 440) (write : UserSpan p.writable vm 440)
    (item : UserSpan p.readable (StackPush.slot main d) 24) (array : readLE m (vm + 288) 8 = main)
    (slice : SliceAt m (StackPush.slot main d) buf len cap)
    (ptr : r 0 = vm + 288) (depth : r 3 = word (d + 1)) (idx : r 2 = 0) (pos : r 6 = word (d + 1)) :
    CheckedArrives p ⟨btcdAMD64NipNBase + 137, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NipNBase + 544 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 10 = buf ∧ t.regs 11 = len ∧ t.regs 1 = cap ∧
      t.mem = storeLE 8 m (vm + 296) (word d)) := by
  obtain ⟨data, size, capacity⟩ := slice
  simp only [show ∀ a : Word, a + 0 = a from fun a => BitVec.add_zero a] at data
  x86_block mapped
  simp only [zeroPlus, ptr, pos, idx, BitVec.add_assoc, BitVec.reduceAdd]
  have arr : readLE m (vm + 288#64) 8 = main := array
  simp only [arr, stackSlotAddress, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  iterate 3 refine ⟨Spend.xSlot item (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroPlus, ptr, depth, BitVec.add_assoc, BitVec.reduceAdd]
  have prev : word (d + 1) + -1 = word d := by
    rw [word, BitVec.ofNat_add, BitVec.add_assoc]
    exact BitVec.add_zero _
  simp only [prev]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have image := mapped.afterStore 8 (word d) (safe.storeField 296 8 (by decide))
  x86_block image
  refine ⟨?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, data, size, capacity, rfl⟩
  dsimp only
  decide

/-- At index zero the method loads all three words of the single
slice and writes length zero to the main stack header. -/
theorem nipTop (mapped : Mapped btcdAMD64NipNBase btcdAMD64NipN m)
    (ex : UserSpan p.executable btcdAMD64NipNBase btcdAMD64NipN.size)
    (safe : DisjointRead vm 440 btcdAMD64NipNBase btcdAMD64NipN.size)
    (read : UserSpan p.readable vm 440) (write : UserSpan p.writable vm 440)
    (item : UserSpan p.readable main 24) (array : readLE m (vm + 288) 8 = main)
    (slice : SliceAt m main buf len cap)
    (ptr : r 0 = vm + 288) (depth : r 3 = 1) (idx : r 2 = 0) (pos : r 6 = 1) :
    CheckedArrives p ⟨btcdAMD64NipNBase + 137, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NipNBase + 544 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 10 = buf ∧ t.regs 11 = len ∧ t.regs 1 = cap ∧
      t.mem = storeLE 8 m (vm + 296) 0) := by
  apply nipTopAt (d := 0) mapped ex safe read write _ array _ ptr depth idx pos
  · simpa [StackPush.slot, word] using item
  · simpa [StackPush.slot, word] using slice

/-- The linked epilogue returns the removed slice in AX, BX and CX,
and a nil error in DI and SI. -/
theorem leaveNipWith {caller ret : Word} (mapped : Mapped btcdAMD64NipNBase btcdAMD64NipN m)
    (ex : UserSpan p.executable btcdAMD64NipNBase btcdAMD64NipN.size)
    (read : UserSpan p.readable sp 440) (top : r 4 = sp + 152)
    (saved : readLE m (sp + 280) 8 = caller)
    (link : readLE m (sp + 288) 8 = ret) (valid : ret.toNat < 2 ^ 47) :
    RunToRet (some p) ⟨btcdAMD64NipNBase + 544, r, f, m, fs⟩ (fun t =>
      t.pc = ret ∧ t.regs 4 = sp + 296 ∧ t.regs 5 = caller ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ t.regs 0 = r 10 ∧ t.regs 3 = r 11 ∧ t.regs 1 = r 1 ∧
      t.regs 7 = 0 ∧ t.regs 6 = 0) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64NipNBase btcdAMD64NipN.size) :=
    Need.some.mpr ex
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have target : (readLE m (sp + 288) 8).toNat < 2 ^ 47 := by rw [link]; exact valid
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), target, link, rfl, saved⟩

/-- The PopBool caller resumes immediately after its call to nipN. -/
theorem leaveNip (mapped : Mapped btcdAMD64NipNBase btcdAMD64NipN m)
    (ex : UserSpan p.executable btcdAMD64NipNBase btcdAMD64NipN.size)
    (read : UserSpan p.readable sp 440) (top : r 4 = sp + 152)
    (saved : readLE m (sp + 280) 8 = sp + 312)
    (link : readLE m (sp + 288) 8 = btcdAMD64PopBoolBase + 22) :
    RunToRet (some p) ⟨btcdAMD64NipNBase + 544, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64PopBoolBase + 22 ∧ t.regs 4 = sp + 296 ∧ t.regs 5 = sp + 312 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ t.regs 0 = r 10 ∧ t.regs 3 = r 11 ∧ t.regs 1 = r 1 ∧
      t.regs 7 = 0 ∧ t.regs 6 = 0) := by
  exact leaveNipWith mapped ex read top saved link (by decide)

/-- The saved PopBool base pointer and the decremented depth are
the only changes made by the nipN fast path. -/
def nippedAt (m : Memory) (sp vm : Word) (d : Nat) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 280) (sp + 312)) (vm + 296) (word d)

/-- The saved PopBool base pointer and the decremented depth are
the only changes made by the one-item nipN path. -/
def nipped (m : Memory) (sp vm : Word) : Memory :=
  nippedAt m sp vm 0

/-- The saved frame pointer and the decremented depth are the only
stores when nipN removes the top item with an arbitrary caller. -/
def nippedWith (m : Memory) (sp vm caller : Word) (d : Nat) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 280) caller) (vm + 296) (word d)

/-- Compose the caller's checked entry and epilogue with the common
slice read and depth decrement. -/
theorem nipWith {caller ret : Word}
    (mapped : Mapped btcdAMD64NipNBase btcdAMD64NipN m)
    (ex : UserSpan p.executable btcdAMD64NipNBase btcdAMD64NipN.size)
    (safe : DisjointRead sp 440 btcdAMD64NipNBase btcdAMD64NipN.size)
    (code : DisjointRead vm 440 btcdAMD64NipNBase btcdAMD64NipN.size)
    (read : UserSpan p.readable vm 440) (update : UserSpan p.writable vm 440)
    (array : UserSpan p.readable (StackPush.slot main d) 24)
    (apart : DisjointRead sp 440 vm 440) (item : DisjointRead (StackPush.slot main d) 24 sp 440)
    (head : SliceAt m (vm + 288) main (word (d + 1)) 1003)
    (slice : SliceAt m (StackPush.slot main d) buf len cap)
    (link : readLE m (sp + 288) 8 = ret)
    (entry : CheckedArrives p ⟨btcdAMD64NipNBase, r, f, m, fs⟩ (fun t =>
        t.pc = btcdAMD64NipNBase + 137 ∧ t.regs 4 = sp + 152 ∧ t.regs 5 = sp + 280 ∧
        t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
        t.regs 0 = vm + 288 ∧ t.regs 3 = word (d + 1) ∧ t.regs 2 = 0 ∧ t.regs 6 = word (d + 1) ∧
        t.mem = storeLE 8 m (sp + 280) caller))
    (leave : ∀ {m : Memory} {r : Nat → Word} {f : Flags},
      Mapped btcdAMD64NipNBase btcdAMD64NipN m → r 4 = sp + 152 →
      readLE m (sp + 280) 8 = caller → readLE m (sp + 288) 8 = ret →
      RunToRet (some p) ⟨btcdAMD64NipNBase + 544, r, f, m, fs⟩ (fun t =>
        t.pc = ret ∧ t.regs 4 = sp + 296 ∧ t.regs 5 = caller ∧
        t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
        t.mem = m ∧ t.regs 0 = r 10 ∧ t.regs 3 = r 11 ∧ t.regs 1 = r 1 ∧
        t.regs 7 = 0 ∧ t.regs 6 = 0)) :
    Returns p ⟨btcdAMD64NipNBase, r, f, m, fs⟩ (fun t =>
      t.pc = ret ∧ t.regs 4 = sp + 296 ∧ t.regs 5 = caller ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = nippedWith m sp vm caller d ∧ t.regs 0 = buf ∧ t.regs 3 = len ∧ t.regs 1 = cap ∧
      t.regs 7 = 0 ∧ t.regs 6 = 0) := by
  obtain ⟨_, ⟨pc, a, fl, heap, tls⟩, path, addr, rsp, _, g, seg, lo, hi, recv, depth,
    index, pos, mem⟩ := entry
  dsimp only at addr rsp g seg lo hi recv depth index pos mem
  subst pc heap tls
  have slot := safe.storeField 280 8 (by decide)
  have image := mapped.afterStore 8 caller slot
  have engine := apart.storeField 280 8 (by decide)
  have items := item.flip.storeField 280 8 (by decide)
  have keep (off : Word) (fits : off.toNat + 8 ≤ 24) :
      readLE (storeLE 8 m (sp + 280#64) caller)
        (StackPush.slot main d + off) 8 = readLE m (StackPush.slot main d + off) 8 :=
    DisjointRead.read_store (by simpa using items.field off.toNat 8 fits) _ _
  obtain ⟨_, ⟨pc, b, flags, out, tls⟩, run, ready, stack, _, thread, seg, low, high,
    data, size, capacity, same⟩ :=
    nipTopAt (f := fl) (fs := fs) image ex code read update array
      (((engine.field 288 8 (by decide)).read_store _ _).trans (by simpa using head.1))
      (buf := buf) (len := len) (cap := cap)
      (by simp (disch := decide) only [SliceAt, keep]; exact slice) recv depth index pos
  dsimp only at ready stack thread seg low high data size capacity same
  subst pc out tls
  have final := image.afterStore 8 (word d) (code.storeField 296 8 (by decide))
  have limit := apart.flip.storeField 296 8 (by decide)
  obtain ⟨before, t, tail, decoded, last, dest, top', bp, g', fs', l, h, endMem,
    data', len', cap', nil, zero⟩ :=
    leave (f := flags) final (stack.trans rsp)
      (((limit.field 280 8 (by decide)).read_store _ _).trans (Scan.read_eight _ _ _))
      (((limit.field 288 8 (by decide)).read_store _ _).trans
        (by simp (disch := decide) only [DisjointRead.read_field]; exact link))
  exact ⟨before, t, path.trans (run.trans tail), decoded, last, dest, top', bp,
    g'.trans (thread.trans g), fs', l.trans (low.trans lo), h.trans (high.trans hi),
    endMem, data'.trans data, len'.trans size, cap'.trans capacity, nil, zero⟩

/-- The checked method removes and returns the last slice, with
a nil error, to the instruction after PopBool's call. -/
theorem nipAt (mapped : Mapped btcdAMD64NipNBase btcdAMD64NipN m)
    (ex : UserSpan p.executable btcdAMD64NipNBase btcdAMD64NipN.size)
    (safe : DisjointRead sp 440 btcdAMD64NipNBase btcdAMD64NipN.size)
    (code : DisjointRead vm 440 btcdAMD64NipNBase btcdAMD64NipN.size)
    (write : UserSpan p.writable sp 440) (frame : UserSpan p.readable sp 440)
    (read : UserSpan p.readable vm 440) (update : UserSpan p.writable vm 440)
    (array : UserSpan p.readable (StackPush.slot main d) 24)
    (apart : DisjointRead sp 440 vm 440) (item : DisjointRead (StackPush.slot main d) 24 sp 440)
    (top : r 4 = sp + 288) (base : r 5 = sp + 312)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 280).toNat)
    (ptr : r 0 = vm + 288) (idx : r 3 = 0)
    (head : SliceAt m (vm + 288) main (word (d + 1)) 1003) (bound : d < 1000)
    (slice : SliceAt m (StackPush.slot main d) buf len cap)
    (link : readLE m (sp + 288) 8 = btcdAMD64PopBoolBase + 22) :
    Returns p ⟨btcdAMD64NipNBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64PopBoolBase + 22 ∧ t.regs 4 = sp + 296 ∧ t.regs 5 = sp + 312 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = nippedAt m sp vm d ∧ t.regs 0 = buf ∧ t.regs 3 = len ∧ t.regs 1 = cap ∧
      t.regs 7 = 0 ∧ t.regs 6 = 0) := by
  have one : readLE m (vm + 296) 8 = word (d + 1) := by simpa [BitVec.add_assoc] using head.2.1
  exact nipWith mapped ex safe code read update array apart item head slice link
    (nipEntryAt mapped ex safe write read apart top base guard room ptr idx one bound)
    (fun image => leaveNip image ex frame)

/-- The checked method removes and returns the first slice, with
a nil error, to the instruction after PopBool's call. -/
theorem nip (mapped : Mapped btcdAMD64NipNBase btcdAMD64NipN m)
    (ex : UserSpan p.executable btcdAMD64NipNBase btcdAMD64NipN.size)
    (safe : DisjointRead sp 440 btcdAMD64NipNBase btcdAMD64NipN.size)
    (code : DisjointRead vm 440 btcdAMD64NipNBase btcdAMD64NipN.size)
    (write : UserSpan p.writable sp 440) (frame : UserSpan p.readable sp 440)
    (read : UserSpan p.readable vm 440) (update : UserSpan p.writable vm 440)
    (array : UserSpan p.readable main 24)
    (apart : DisjointRead sp 440 vm 440) (item : DisjointRead main 24 sp 440)
    (top : r 4 = sp + 288) (base : r 5 = sp + 312)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 280).toNat)
    (ptr : r 0 = vm + 288) (idx : r 3 = 0)
    (head : SliceAt m (vm + 288) main 1 1003) (slice : SliceAt m main buf len cap)
    (link : readLE m (sp + 288) 8 = btcdAMD64PopBoolBase + 22) :
    Returns p ⟨btcdAMD64NipNBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64PopBoolBase + 22 ∧ t.regs 4 = sp + 296 ∧ t.regs 5 = sp + 312 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = nipped m sp vm ∧ t.regs 0 = buf ∧ t.regs 3 = len ∧ t.regs 1 = cap ∧
      t.regs 7 = 0 ∧ t.regs 6 = 0) := by
  apply nipAt (d := 0) mapped ex safe code write frame read update _ apart _ top base
    guard room ptr idx head (by decide) _ link
  · simpa [StackPush.slot, word] using array
  · simpa [StackPush.slot, word] using item
  · simpa [StackPush.slot, word] using slice

end BtcLean.Impl.ISA.X86.Execute
