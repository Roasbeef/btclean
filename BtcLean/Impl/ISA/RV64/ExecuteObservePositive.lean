import BtcLean.Impl.ISA.RV64.ExecutePopPositive

/-!
  # The RV64 final condition pops a positive constant

  The two return paths share a memory state after popping.
  The Boolean is in the result register. The checked payload
  load reads the fresh allocation through the popped header.

  Checked claims:
  * A one-byte stack item from 1 through 16 makes PopBool return
    true and nil.
  * With the preserved Step data the linked final condition
    reaches the true branch.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps word)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect during : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g : Word} {s t start : State}
  {respond : State → Option State} {buf : Word} {n : Nat} {op : UInt8} {out : Memory}

/-- The two nested calls have returned a true Boolean and nil
error to the final check. -/
def PoppedTrue (m : Memory) (sp vm g : Word) (t : State) : Prop :=
  t.pc = btcdRV64CheckErrorConditionBase + 282 ∧ t.regs 2 = sp + 208 ∧
  t.regs 27 = g ∧ t.regs 10 = 1 ∧ t.regs 11 = 0 ∧ t.regs 12 = 0 ∧
  t.mem = falseMemory m sp vm

/-- The nested frames fit in the old Step frame. The sole item
encodes a small positive number, so PopBool returns true. -/
theorem AtPop.positive (req : AtPop m sp vm g t)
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
    (data : Span p.readable main 24) (first : main.toNat % 8 = 0)
    (apart : DisjointRead sp 296 vm 440) (slot : DisjointRead sp 296 main 24)
    (head : SliceAt m (vm + 288) main 1 1003) (slice : SliceAt m main buf 1 9)
    (access : DataAccess p.readable buf 1) (stack : DisjointRead sp 296 buf 1)
    (outside : DisjointRead vm 440 buf 1) (byte : readLE m buf 1 = BitVec.ofNat 64 n)
    (lo : 0 < n) (hi : n ≤ 16) :
    Returns p t (PoppedTrue m sp vm g) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, dest, top, thread, ptr, same⟩ := req
  dsimp only at addr dest top thread ptr same
  subst pc out
  have stored := beforePop_framed m sp
  have rsp := Spend.rvSlot (off := 48) (n := 8) read aligned (by decide) (by decide) (by decide)
  have hdr := Spend.rvSlot (off := 288) (n := 8) engine align (by decide) (by decide) (by decide)
  have field (off : Word) (fits : off.toNat + 8 ≤ 24) :=
    stored (main + off) 8 (by simpa using slot.field off.toNat 8 fits)
  have elem : SliceAt (beforePop m sp) main buf 1 9 := by
    simp (disch := decide) only [SliceAt, field]
    exact slice
  have firstPtr : readLE (beforePop m sp) (vm + 288) 8 = main :=
    (stored _ _ (apart.field 288 8 (by decide))).trans (by simpa using head.1)
  have depth : readLE (beforePop m sp) (vm + 288 + 8) 8 = 1 := by
    have preserved := stored _ _ (apart.field 296 8 (by decide))
    rw [BitVec.add_assoc]
    exact preserved.trans (by simpa [BitVec.add_assoc] using head.2.1)
  have depthAccess : DataAccess p.writable (vm + 288 + 8) 8 := by
    rw [BitVec.add_assoc]
    exact Spend.rvSlot update align (by decide) (by decide) (by decide)
  have space := popRoom read room
  have value := (stored _ _ stack).trans byte
  have nz : readLE (beforePop m sp) buf 1 ≠ 0 := by
    rw [value]
    interval_cases n <;> decide
  have pos : readLE (beforePop m sp) buf 1 ≠ 128 := by
    rw [value]
    interval_cases n <;> decide
  obtain ⟨before, u, path, ret, last, back, rsp', tg, mem, yes, ok, err⟩ :=
    popPositive (r := rs) (sp := sp + 48) (stored.mapped safe pop) ex
      (safe.storeField 48 160 (by decide)) (stored.mapped nipSafe nip) nipEx
      (nipSafe.storeField 48 160 (by decide)) (write.field 48 160 (by decide))
      (read.field 48 160 (by decide)) rsp.1 (by rw [BitVec.add_assoc]; exact top) space.1
      (by rw [thread]; exact guard) (by rw [thread]; exact clear.storeField 48 160 (by decide))
      (by rw [thread, stored _ _ clear]; exact space.2.1) (engine.field 288 24 (by decide))
      hdr.1 depthAccess data first ((apart.field 288 24 (by decide)).storeField 48 160 (by decide))
      (slot.storeField 48 160 (by decide)) ptr firstPtr depth elem access
      (stack.storeField 48 160 (by decide))
      (by rw [BitVec.add_assoc]; exact outside.storeField 296 8 (by decide)) nz pos
      (by rw [dest]; decide)
  rw [dest] at mem
  exact ⟨before, u, path, ret, last, back.trans dest, rsp'.trans top, tg.trans thread,
    yes, ok, err, mem⟩

/-- The linked final check observes the positive byte through the
actual slice header and reaches the true Boolean result. -/
theorem PositiveCondition.observe
    (req : PositiveCondition p live m old vm main ra (r 27) buf n t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : CheckImages p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) [op])
    (clear : Clear old vm 440) (item : Clear old main 24) (free : StackClear live old)
    (lo : 0 < n) (hi : n ≤ 16) :
    CheckedArrives p t (PoppedTrue t.mem (base old) vm (r 27)) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, dest, top, thread, receiver, last, data⟩ := req
  dsimp only at addr dest top thread receiver last data
  subst pc
  obtain ⟨_, plain, head, slice, byte, access, stack, outside, kept⟩ := data
  have engine := (returnedFrame h).engine
  have items := h.2.2.2.2.2.2.2.1
  have check := reuse free (images.check.after kept)
  have pop := reuse free (images.pop.after kept)
  have nip := reuse free (images.nip.after kept)
  have layout := ctx.access.layout
  have write := region layout.write env.write
  have read := region layout.read env.read
  have align := aligned layout.read layout.aligned
  have room : (readLE out (r 27 + 16) 8).toNat < (base old).toNat := by
    rw [kept _ _ ctx.guard ctx.apart]
    exact (enough layout.write env.write ctx.room).2.2
  have one : readLE out (vm + 296) 8 = 1 := by simpa [BitVec.add_assoc] using head.2.1
  obtain ⟨u, path, arg⟩ :=
    toPop check.1 check.2.1 check.2.2.2 write align top
      (by rw [thread]; exact ctx.access.guard) (by rw [thread]; exact room)
      engine.1.2.1 engine.2.2.1 (separate clear).1 receiver last dest plain one
  rw [thread] at arg
  obtain ⟨_, v, run, _, ret, result⟩ :=
    arg.positive pop.1 pop.2.1 pop.2.2.2 nip.1 nip.2.1 nip.2.2.2 write read align
      ctx.access.guard (separate (free _ _ ctx.guard ctx.apart)).1 room
      engine.1.2.1 engine.2.2.1 engine.2.1
      (by simpa using items.1.2.1.field 0 24 (by decide)) items.2.2.1
      (separate clear).1 (separate item).1 head slice access stack outside byte lo hi
  exact ⟨v, path.trans (run.tail ret), result⟩

end BtcLean.Impl.ISA.RV64.Execute
