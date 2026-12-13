import BtcLean.Impl.ISA.RV64.ExecuteNip

/-!
  # The RV64 PopBool call for an empty slice

  The method calls nipN at index zero. With a successful return
  and a zero length, its Boolean loop exits before reading a byte.
  An empty slice therefore needs no readable payload.

  Checked claims:
  * The nested method receives the original stack and index zero.
  * The empty slice returns false and a nil error.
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

/-- PopBool saves its caller link below the condition frame. -/
theorem popEntry
    (mapped : Mapped btcdRV64PopBoolBase btcdRV64PopBool m)
    (ex : TextAccess p btcdRV64PopBoolBase btcdRV64PopBool.size)
    (safe : DisjointRead sp 24 btcdRV64PopBoolBase btcdRV64PopBool.size)
    (write : Span p.writable sp 24) (align : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 24) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 24).toNat) :
    CheckedArrives p ⟨btcdRV64PopBoolBase, r, m⟩ (fun t =>
      t.pc = btcdRV64PopBoolBase + 28 ∧ t.regs 2 = sp ∧
      t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧
      t.mem = storeLE 8 m (sp + 0#64) (r 1)) := by
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [stack, ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have image := mapped.afterStore 8 (r 1) (safe.storeField 0 8 (by decide))
  rv_block image
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  rw [store64_twice]
  exact ⟨_, .refl, rfl, BitVec.add_zero _, rfl, rfl, rfl⟩

/-- PopBool calls nipN with the stack receiver and index zero. -/
theorem callNip (mapped : Mapped btcdRV64PopBoolBase btcdRV64PopBool m)
    (ex : TextAccess p btcdRV64PopBoolBase btcdRV64PopBool.size) (r : Nat → Word) :
    CheckedArrives p ⟨btcdRV64PopBoolBase + 28, r, m⟩ (fun t =>
      t.pc = btcdRV64NipNBase ∧ t.regs 1 = btcdRV64PopBoolBase + 36 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧ t.regs 11 = 0 ∧ t.mem = m) := by
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- PopBool returns false and a nil error when nipN succeeds with
a zero length. The slice pointer may be arbitrary. -/
theorem leavePopEmpty (mapped : Mapped btcdRV64PopBoolBase btcdRV64PopBool m)
    (ex : TextAccess p btcdRV64PopBoolBase btcdRV64PopBool.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) (nil : r 13 = 0) (empty : r 11 = 0) :
    RunToRet (some p) ⟨btcdRV64PopBoolBase + 36, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 24 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = 0 ∧ t.regs 11 = 0 ∧ t.regs 12 = 0) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64PopBoolBase btcdRV64PopBool.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [nil, ite_eq_right (by decide)]
  rv_block mapped
  rv_block mapped
  rw [empty, ite_eq_left (by decide)]
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

/-- The two links saved by PopBool and nipN followed by the main
stack length store. The base is the bottom of the nipN frame. -/
def popped (m : Memory) (sp vm ra : Word) : Memory :=
  nipped (storeLE 8 m ((sp + 136) + 0) ra) sp vm (btcdRV64PopBoolBase + 36)

/-- The pop modifies only the two linked frames and the stack depth. -/
theorem popped_read {addr : Word} {n : Nat}
    (frame : DisjointRead sp 160 addr n) (depth : DisjointRead (vm + 8) 8 addr n)
    (m : Memory) (ra : Word) :
    readLE (popped m sp vm ra) addr n = readLE m addr n := by
  have first := (frame.storeField 136 24 (by decide)).storeField 0 8 (by decide)
  exact (depth.read_store _ _).trans (((frame.storeField 0 8 (by decide)).read_store _ _).trans
    (first.read_store _ _))

/-- The saved PopBool link survives nipN's link and depth stores. -/
theorem popped_link (clear : DisjointRead sp 160 vm 24) (m : Memory) (ra : Word) :
    readLE (popped m sp vm ra) (sp + 136) 8 = ra := by
  have depth := (clear.flip.storeField 8 8 (by decide)).field 136 8 (by decide)
  unfold popped nipped
  erw [depth.read_store]
  simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat,
    DisjointRead.read_field, Scan.read_eight]

/-- The linked PopBool call at depth one reaches its nested nipN
return with the sole slice, a nil error and depth zero. -/
theorem popOne (mapped : Mapped btcdRV64PopBoolBase btcdRV64PopBool m)
    (ex : TextAccess p btcdRV64PopBoolBase btcdRV64PopBool.size)
    (safe : DisjointRead sp 160 btcdRV64PopBoolBase btcdRV64PopBool.size)
    (nip : Mapped btcdRV64NipNBase btcdRV64NipN m)
    (nipEx : TextAccess p btcdRV64NipNBase btcdRV64NipN.size)
    (nipSafe : DisjointRead sp 160 btcdRV64NipNBase btcdRV64NipN.size)
    (write : Span p.writable sp 160) (read : Span p.readable sp 160)
    (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp + 160) (fits : sp.toNat + 160 < 2 ^ 64)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (clear : DisjointRead sp 160 (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat)
    (header : Span p.readable vm 24) (align : vm.toNat % 8 = 0)
    (update : DataAccess p.writable (vm + 8) 8)
    (data : Span p.readable main 24) (first : main.toNat % 8 = 0)
    (apart : DisjointRead sp 160 vm 24) (slot : DisjointRead sp 160 main 24)
    (ptr : r 10 = vm) (basePtr : readLE m vm 8 = main) (depth : readLE m (vm + 8) 8 = 1)
    (elem : SliceAt m main value len cap) :
    Returns p ⟨btcdRV64PopBoolBase, r, m⟩ (fun t =>
      t.pc = btcdRV64PopBoolBase + 36 ∧ t.regs 2 = sp + 136 ∧ t.regs 27 = r 27 ∧
      t.mem = popped m sp vm (r 1) ∧ t.regs 10 = value ∧ t.regs 11 = len ∧ t.regs 12 = cap ∧
      t.regs 13 = 0 ∧ t.regs 14 = 0) := by
  have access := Spend.rvSlot (off := 136) (n := 8) read aligned
    (by decide) (by decide) (by decide)
  have eq : sp + 136 + 24 = sp + 160 := by rw [BitVec.add_assoc]; rfl
  have bound : (sp + 128).toNat < (sp + 160).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add]
    change (sp.toNat + 128) % 2 ^ 64 < (sp.toNat + 160) % 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt fits]
    omega
  obtain ⟨⟨pc, a, out⟩, entry, ready, rsp, g, receiver, same⟩ :=
    popEntry (sp := sp + 136) mapped ex (safe.storeField 136 24 (by decide))
      (write.field 136 24 (by decide)) access.1 (stack.trans eq.symm) guard
      (by rw [eq]; exact room.trans bound)
  dsimp only at ready rsp g receiver same
  subst pc out
  obtain ⟨⟨pc, b, out⟩, call, start, addr, top, tg, arg, zero, mem⟩ :=
    callNip (entry.mapped mapped ex.2) ex a
  dsimp only at start addr top tg arg zero mem
  subst pc out
  have path := entry.trans call
  have saved : Framed m (storeLE 8 m ((sp + 136) + 0#64) (r 1)) (sp + 136) 24 :=
    Framed.write (by decide) (fun _ _ _ => rfl)
  have keep {a : Word} {n : Nat} (sep : DisjointRead sp 160 a n) :=
    saved _ _ (sep.storeField 136 24 (by decide))
  have slice : SliceAt (storeLE 8 m ((sp + 136) + 0#64) (r 1)) main value len cap := by
    have field (off : Word) (fits : off.toNat + 8 ≤ 24) :=
      keep (a := main + off) (n := 8) (by simpa using slot.field off.toNat 8 fits)
    simp (disch := decide) only [SliceAt, field]
    exact elem
  have head : readLE (storeLE 8 m ((sp + 136) + 0#64) (r 1)) vm 8 = main :=
    (keep (by simpa using apart.field 0 8 (by decide))).trans basePtr
  have thread := tg.trans g
  have link : DataAccess p.readable sp 8 :=
    ⟨aligned, by simpa using read.field 0 8 (by decide)⟩
  obtain ⟨before, t, run, ret, last, dest, back, goroutine, out, result⟩ :=
    nipOne (r := b) (CheckedTrace.mapped path nip nipEx.2) nipEx
      (by simpa using nipSafe.storeField 0 136 (by decide))
      (by simpa using write.field 0 136 (by decide)) aligned link (top.trans rsp)
      (by rw [thread]; exact guard) (by rw [thread, keep clear]; exact room) header align
      update data first (by simpa using apart.storeField 0 136 (by decide))
      (by simpa using slot.storeField 0 136 (by decide)) (arg.trans (receiver.trans ptr)) zero
      (by rw [addr]; decide) head ((keep (apart.field 8 8 (by decide))).trans depth) slice
  rw [addr] at out
  exact ⟨before, t, path.trans run, ret, last, dest.trans addr, back.trans (top.trans rsp),
    goroutine.trans thread, out, result⟩

/-- A single zero-length element is removed and returned as false.
The original caller link is restored and the error interface is nil. -/
theorem popEmpty (mapped : Mapped btcdRV64PopBoolBase btcdRV64PopBool m)
    (ex : TextAccess p btcdRV64PopBoolBase btcdRV64PopBool.size)
    (safe : DisjointRead sp 160 btcdRV64PopBoolBase btcdRV64PopBool.size)
    (nip : Mapped btcdRV64NipNBase btcdRV64NipN m)
    (nipEx : TextAccess p btcdRV64NipNBase btcdRV64NipN.size)
    (nipSafe : DisjointRead sp 160 btcdRV64NipNBase btcdRV64NipN.size)
    (write : Span p.writable sp 160) (read : Span p.readable sp 160)
    (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp + 160) (fits : sp.toNat + 160 < 2 ^ 64)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (clear : DisjointRead sp 160 (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat)
    (header : Span p.readable vm 24) (align : vm.toNat % 8 = 0)
    (update : DataAccess p.writable (vm + 8) 8)
    (data : Span p.readable main 24) (first : main.toNat % 8 = 0)
    (apart : DisjointRead sp 160 vm 24) (slot : DisjointRead sp 160 main 24)
    (ptr : r 10 = vm) (basePtr : readLE m vm 8 = main) (depth : readLE m (vm + 8) 8 = 1)
    (elem : SliceAt m main value 0 cap) (even : r 1 &&& ~~~1 = r 1) :
    Returns p ⟨btcdRV64PopBoolBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = popped m sp vm (r 1) ∧
      t.regs 10 = 0 ∧ t.regs 11 = 0 ∧ t.regs 12 = 0) := by
  obtain ⟨_, ⟨pc, a, out⟩, call, _, step, addr, top, g, same, _, empty, _, nil, _⟩ :=
    popOne mapped ex safe nip nipEx nipSafe write read aligned stack fits guard clear room
      header align update data first apart slot ptr basePtr depth elem
  dsimp only at addr top g same empty nil
  subst pc out
  have trace := call.tail step
  have image := CheckedTrace.mapped trace mapped ex.2
  have link := Spend.rvSlot (off := 136) (n := 8) read aligned
    (by decide) (by decide) (by decide)
  obtain ⟨before, t, path, ret, last, dest, back, goroutine, result⟩ :=
    leavePopEmpty image ex top (popped_link apart m (r 1)) even link nil empty
  rw [BitVec.add_assoc, show (136 : Word) + 24 = 160 by rfl] at back
  exact ⟨before, t, trace.trans path, ret, last, dest, back.trans stack.symm,
    goroutine.trans g, result⟩

end BtcLean.Impl.ISA.RV64.Execute
