import BtcLean.Impl.ISA.RV64.ExecuteNipSlot

/-!
  # The RV64 pop of the last slice.

  The checked PopBool call invokes nipN with index zero. Its
  callee computes the top slot from the actual nonzero depth.

  Checked claims:
  * The call returns the last slice with a nil error.
  * Only two saved links and the depth word are written.
  * The PopBool return link is preserved.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}

variable {buf value size : Word}

/-- The nipN call saves its link and writes the remaining depth. -/
def nippedAt (m : Memory) (sp vm ra : Word) (d : Nat) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 0) ra) (vm + 8) (word d)

/-- Removing the top item returns its exact slice and a nil
error and leaves the preceding items on the stack. -/
theorem nipTop (bound : d + 1 ≤ 2 ^ 31)
    (mapped : Mapped btcdRV64NipNBase btcdRV64NipN m)
    (ex : TextAccess p btcdRV64NipNBase btcdRV64NipN.size)
    (safe : DisjointRead sp 136 btcdRV64NipNBase btcdRV64NipN.size)
    (write : Span p.writable sp 136) (aligned : sp.toNat % 8 = 0)
    (link : DataAccess p.readable sp 8) (stack : r 2 = sp + 136)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat)
    (read : Span p.readable vm 24) (align : vm.toNat % 8 = 0)
    (update : DataAccess p.writable (vm + 8) 8)
    (data : Span p.readable (StackPush.slot main d) 24)
    (first : (StackPush.slot main d).toNat % 8 = 0)
    (apart : DisjointRead sp 136 vm 24)
    (slot : DisjointRead sp 136 (StackPush.slot main d) 24)
    (ptr : r 10 = vm) (zero : r 11 = 0) (even : r 1 &&& ~~~1 = r 1)
    (basePtr : readLE m vm 8 = main) (depth : readLE m (vm + 8) 8 = word (d + 1))
    (elem : SliceAt m (StackPush.slot main d) value len cap) :
    Returns p ⟨btcdRV64NipNBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = nippedAt m sp vm (r 1) d ∧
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
  have item : SliceAt (storeLE 8 m (sp + 0#64) (r 1))
      (StackPush.slot main d) value len cap := by
    have keep (off : Word) (fits : off.toNat + 8 ≤ 24) :=
      saved (StackPush.slot main d + off) 8 (by simpa using slot.field off.toNat 8 fits)
    simp (disch := decide) only [SliceAt, keep]
    exact elem
  obtain ⟨⟨pc, b, out⟩, test, start, rsp, tg, receiver, index, one, mem⟩ :=
    nipIndexAt bound image ex read align (addr.trans ptr) (idx.trans zero) header
  dsimp only at start rsp tg receiver index one mem
  subst pc out
  obtain ⟨⟨pc, c, out⟩, take, endPC, sp', g', val, size, capacity, same⟩ :=
    nipLoadAt bound image ex read align update data first receiver index one array item
  dsimp only at endPC sp' g' val size capacity same
  subst pc out
  have ret : readLE (nippedAt m sp vm (r 1) d) sp 8 = r 1 := by
    have safeLink : DisjointRead (vm + 8) 8 sp 8 := by
      simpa using (apart.flip.storeField 8 8 (by decide)).field 0 8 (by decide)
    unfold nippedAt
    rw [safeLink.read_store]
    simpa using Scan.read_eight m sp (r 1)
  obtain ⟨before, t, tail, decoded, last, dest, back, goroutine, mem, data', len', cap', ok⟩ :=
    leaveNip (take.mapped image ex.2) ex (sp'.trans (rsp.trans top)) ret even link
  exact ⟨before, t, entry.trans (test.trans (take.trans tail)), decoded, last, dest,
    back.trans stack.symm, goroutine.trans (g'.trans (tg.trans g)), mem, data'.trans val,
    len'.trans size, cap'.trans capacity, ok⟩

/-- The two calls have saved their links and the main depth
has decreased by one. -/
def poppedAt (m : Memory) (sp vm ra : Word) (d : Nat) : Memory :=
  nippedAt (storeLE 8 m ((sp + 136) + 0) ra) sp vm (btcdRV64PopBoolBase + 36) d

/-- The pop modifies only the two linked frames and the stack depth. -/
theorem poppedAt_read (d : Nat) {addr : Word} {n : Nat}
    (frame : DisjointRead sp 160 addr n) (depth : DisjointRead (vm + 8) 8 addr n)
    (m : Memory) (ra : Word) :
    readLE (poppedAt m sp vm ra d) addr n = readLE m addr n := by
  have first := (frame.storeField 136 24 (by decide)).storeField 0 8 (by decide)
  exact (depth.read_store _ _).trans (((frame.storeField 0 8 (by decide)).read_store _ _).trans
    (first.read_store _ _))

/-- The saved PopBool link survives nipN's link and depth stores. -/
theorem poppedAt_link (d : Nat) (clear : DisjointRead sp 160 vm 24) (m : Memory) (ra : Word) :
    readLE (poppedAt m sp vm ra d) (sp + 136) 8 = ra := by
  have depth := (clear.flip.storeField 8 8 (by decide)).field 136 8 (by decide)
  unfold poppedAt nippedAt
  erw [depth.read_store]
  simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat,
    DisjointRead.read_field, Scan.read_eight]

/-- The linked PopBool call at positive depth reaches its
nested nipN return with the last slice and a nil error. -/
theorem popTop (bound : d + 1 ≤ 2 ^ 31)
    (mapped : Mapped btcdRV64PopBoolBase btcdRV64PopBool m)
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
    (data : Span p.readable (StackPush.slot main d) 24)
    (first : (StackPush.slot main d).toNat % 8 = 0)
    (apart : DisjointRead sp 160 vm 24)
    (slot : DisjointRead sp 160 (StackPush.slot main d) 24)
    (ptr : r 10 = vm) (basePtr : readLE m vm 8 = main) (depth : readLE m (vm + 8) 8 = word (d + 1))
    (elem : SliceAt m (StackPush.slot main d) value len cap) :
    Returns p ⟨btcdRV64PopBoolBase, r, m⟩ (fun t =>
      t.pc = btcdRV64PopBoolBase + 36 ∧ t.regs 2 = sp + 136 ∧ t.regs 27 = r 27 ∧
      t.mem = poppedAt m sp vm (r 1) d ∧ t.regs 10 = value ∧ t.regs 11 = len ∧ t.regs 12 = cap ∧
      t.regs 13 = 0 ∧ t.regs 14 = 0) := by
  have access := Spend.rvSlot (off := 136) (n := 8) read aligned
    (by decide) (by decide) (by decide)
  have eq : sp + 136 + 24 = sp + 160 := by rw [BitVec.add_assoc]; rfl
  have higher : (sp + 128).toNat < (sp + 160).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add]
    change (sp.toNat + 128) % 2 ^ 64 < (sp.toNat + 160) % 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt fits]
    omega
  obtain ⟨⟨pc, a, out⟩, entry, ready, rsp, g, receiver, same⟩ :=
    popEntry (sp := sp + 136) mapped ex (safe.storeField 136 24 (by decide))
      (write.field 136 24 (by decide)) access.1 (stack.trans eq.symm) guard
      (by rw [eq]; exact room.trans higher)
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
  have slice : SliceAt (storeLE 8 m ((sp + 136) + 0#64) (r 1))
      (StackPush.slot main d) value len cap := by
    have field (off : Word) (fits : off.toNat + 8 ≤ 24) :=
      keep (a := StackPush.slot main d + off) (n := 8) (by simpa using slot.field off.toNat 8 fits)
    simp (disch := decide) only [SliceAt, field]
    exact elem
  have head : readLE (storeLE 8 m ((sp + 136) + 0#64) (r 1)) vm 8 = main :=
    (keep (by simpa using apart.field 0 8 (by decide))).trans basePtr
  have thread := tg.trans g
  have link : DataAccess p.readable sp 8 :=
    ⟨aligned, by simpa using read.field 0 8 (by decide)⟩
  obtain ⟨before, t, run, ret, last, dest, back, goroutine, out, result⟩ :=
    nipTop (r := b) bound (CheckedTrace.mapped path nip nipEx.2) nipEx
      (by simpa using nipSafe.storeField 0 136 (by decide))
      (by simpa using write.field 0 136 (by decide)) aligned link (top.trans rsp)
      (by rw [thread]; exact guard) (by rw [thread, keep clear]; exact room) header align
      update data first (by simpa using apart.storeField 0 136 (by decide))
      (by simpa using slot.storeField 0 136 (by decide)) (arg.trans (receiver.trans ptr)) zero
      (by rw [addr]; decide) head ((keep (apart.field 8 8 (by decide))).trans depth) slice
  rw [addr] at out
  exact ⟨before, t, path.trans run, ret, last, dest.trans addr, back.trans (top.trans rsp),
    goroutine.trans thread, out, result⟩

end BtcLean.Impl.ISA.RV64.Execute
