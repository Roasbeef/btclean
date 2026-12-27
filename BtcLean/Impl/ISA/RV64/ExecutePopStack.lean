import BtcLean.Impl.ISA.RV64.ExecutePopTop

/-!
  # Converting the last RV64 stack item to a Script Boolean.

  The linked PopBool loop scans the slice returned by nipN.
  Popping the top item leaves all earlier slots in the stack.

  Checked claims:
  * PopBool returns the independent Script Boolean and a nil error.
  * The condition check sees the expected remaining stack depth.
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

/-- At positive depth the checked calls retrieve the top slice,
scan its bytes and return its Script Boolean with a nil error. -/
theorem popFromStack (bound : d + 1 ≤ 2 ^ 31)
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
    (elem : SliceAt m (StackPush.slot main d) buf (word bytes.length) cap)
    (access : Span p.readable buf bytes.length) (limit : bytes.length < 2 ^ 63)
    (outside : DisjointRead sp 160 buf bytes.length)
    (miss : DisjointRead (vm + 8) 8 buf bytes.length)
    (view : ∀ j (hj : j < bytes.length), m (buf + word j) = bytes[j].toBitVec)
    (even : r 1 &&& ~~~1 = r 1) :
    Returns p ⟨btcdRV64PopBoolBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = poppedAt m sp vm (r 1) d ∧
      t.regs 10 = (if Script.castToBool bytes then 1 else 0) ∧
      t.regs 11 = 0 ∧ t.regs 12 = 0) := by
  obtain ⟨_, ⟨pc, a, out⟩, call, _, step, addr, top, g, same, payload, size, _, nil, _⟩ :=
    popTop bound mapped ex safe nip nipEx nipSafe write read aligned stack fits guard clear room
      header align update data first apart slot ptr basePtr depth elem
  dsimp only at addr top g same payload size nil
  subst pc out
  have trace := call.tail step
  have image := CheckedTrace.mapped trace mapped ex.2
  have link := Spend.rvSlot (off := 136) (n := 8) read aligned
    (by decide) (by decide) (by decide)
  have readable (j : Nat) (hj : j < bytes.length) :
      readLE (poppedAt m sp vm (r 1) d) (buf + word j) 1 = word bytes[j].toNat := by
    rw [poppedAt_read d (outside.field j 1 (by omega)) (miss.field j 1 (by omega)),
      readByte, view j hj]
    change bytes[j].toBitVec.zeroExtend 64 = word bytes[j].toBitVec.toNat
    exact (show ∀ x : BitVec 8, x.zeroExtend 64 = word x.toNat from
      fun x => by simp [word]) _
  obtain ⟨before, t, path, ret, last, dest, back, goroutine, result⟩ :=
    leavePopPayload image ex top (poppedAt_link d apart m (r 1)) even link nil payload size
      limit access readable
  rw [BitVec.add_assoc, show (136 : Word) + 24 = 160 by rfl] at back
  exact ⟨before, t, trace.trans path, ret, last, dest, back.trans stack.symm,
    goroutine.trans g, result⟩

/-- The nested frames have saved their links and popped one item. -/
def stackPopMemory (m : Memory) (sp vm : Word) (d : Nat) : Memory :=
  poppedAt (beforePop m sp) (sp + 48) (vm + 288) (btcdRV64CheckErrorConditionBase + 282) d

/-- The condition check receives the popped Boolean, a nil error
and the remaining depth after removing the last item. -/
def PoppedStack (m : Memory) (sp vm g : Word) (d : Nat) (result : Bool) (t : State) : Prop :=
  t.pc = btcdRV64CheckErrorConditionBase + 282 ∧ t.regs 2 = sp + 208 ∧
  t.regs 27 = g ∧ t.regs 10 = (if result then 1 else 0) ∧
  t.regs 11 = 0 ∧ t.regs 12 = 0 ∧ t.mem = stackPopMemory m sp vm d

/-- The condition check receives the independent Boolean of
the item that occupied slot d at incoming depth d plus one. -/
theorem AtPop.stackTop (bound : d + 1 ≤ 2 ^ 31) (req : AtPop m sp vm g t)
    (pop : Mapped btcdRV64PopBoolBase btcdRV64PopBool m)
    (ex : TextAccess p btcdRV64PopBoolBase btcdRV64PopBool.size)
    (safe : DisjointRead sp 296 btcdRV64PopBoolBase btcdRV64PopBool.size)
    (nip : Mapped btcdRV64NipNBase btcdRV64NipN m)
    (nipEx : TextAccess p btcdRV64NipNBase btcdRV64NipN.size)
    (nipSafe : DisjointRead sp 296 btcdRV64NipNBase btcdRV64NipN.size)
    (write : Span p.writable sp 296) (read : Span p.readable sp 296)
    (aligned : sp.toNat % 8 = 0) (guard : DataAccess p.readable (g + 16) 8)
    (clear : DisjointRead sp 296 (g + 16) 8) (room : (readLE m (g + 16) 8).toNat < sp.toNat)
    (engine : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (update : Span p.writable vm 440)
    (data : Span p.readable (StackPush.slot main d) 24)
    (first : (StackPush.slot main d).toNat % 8 = 0)
    (apart : DisjointRead sp 296 vm 440)
    (slot : DisjointRead sp 296 (StackPush.slot main d) 24)
    (head : SliceAt m (vm + 288) main (word (d + 1)) 1003)
    (slice : SliceAt m (StackPush.slot main d) buf (word bytes.length) capacity)
    (access : Span p.readable buf bytes.length)
    (stack : DisjointRead sp 296 buf bytes.length)
    (outside : DisjointRead vm 440 buf bytes.length)
    (limit : bytes.length < 2 ^ 63)
    (view : ∀ j (hj : j < bytes.length), m (buf + word j) = bytes[j].toBitVec) :
    Returns p t (PoppedStack m sp vm g d (Script.castToBool bytes)) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, dest, top, thread, ptr, same⟩ := req
  dsimp only at addr dest top thread ptr same
  subst pc out
  have stored := beforePop_framed m sp
  have rsp := Spend.rvSlot (off := 48) (n := 8) read aligned (by decide) (by decide) (by decide)
  have hdr := Spend.rvSlot (off := 288) (n := 8) engine align (by decide) (by decide) (by decide)
  have field (off : Word) (fits : off.toNat + 8 ≤ 24) :=
    stored (StackPush.slot main d + off) 8 (by simpa using slot.field off.toNat 8 fits)
  have elem : SliceAt (beforePop m sp) (StackPush.slot main d) buf
      (word bytes.length) capacity := by
    simp (disch := decide) only [SliceAt, field]
    exact slice
  have firstPtr : readLE (beforePop m sp) (vm + 288) 8 = main :=
    (stored _ _ (apart.field 288 8 (by decide))).trans (by simpa using head.1)
  have depth : readLE (beforePop m sp) (vm + 288 + 8) 8 = word (d + 1) := by
    have preserved := stored _ _ (apart.field 296 8 (by decide))
    rw [BitVec.add_assoc]
    exact preserved.trans (by simpa [BitVec.add_assoc] using head.2.1)
  have depthAccess : DataAccess p.writable (vm + 288 + 8) 8 := by
    rw [BitVec.add_assoc]
    exact Spend.rvSlot update align (by decide) (by decide) (by decide)
  have space := popRoom read room
  have current (j : Nat) (hj : j < bytes.length) :
      beforePop m sp (buf + word j) = bytes[j].toBitVec := (stored.byte stack hj).trans (view j hj)
  obtain ⟨before, u, path, ret, last, back, rsp', tg, mem, value, ok, err⟩ :=
    popFromStack (r := rs) (sp := sp + 48) bound (stored.mapped safe pop) ex
      (safe.storeField 48 160 (by decide)) (stored.mapped nipSafe nip) nipEx
      (nipSafe.storeField 48 160 (by decide)) (write.field 48 160 (by decide))
      (read.field 48 160 (by decide)) rsp.1 (by rw [BitVec.add_assoc]; exact top) space.1
      (by rw [thread]; exact guard) (by rw [thread]; exact clear.storeField 48 160 (by decide))
      (by rw [thread, stored _ _ clear]; exact space.2.1) (engine.field 288 24 (by decide))
      hdr.1 depthAccess data first ((apart.field 288 24 (by decide)).storeField 48 160 (by decide))
      (slot.storeField 48 160 (by decide)) ptr firstPtr depth elem access limit
      (stack.storeField 48 160 (by decide))
      (by rw [BitVec.add_assoc]; exact outside.storeField 296 8 (by decide)) current
      (by rw [dest]; decide)
  rw [dest] at mem
  exact ⟨before, u, path, ret, last, back.trans dest, rsp'.trans top, tg.trans thread,
    value, ok, err, mem⟩

end BtcLean.Impl.ISA.RV64.Execute
