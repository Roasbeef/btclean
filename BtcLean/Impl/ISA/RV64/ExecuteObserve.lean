import BtcLean.Impl.ISA.RV64.ExecuteToPop

/-!
  # False at the final RV64 script test

  The old Step frame contains the three method frames. The nil
  slice needs no readable payload. The nested
  returns deliver false to the linked condition check.

  Checked claims:
  * PopBool returns false with a nil error to the linked condition.
  * The only changes are the three saved links and the main depth.
  * The public one-byte OP_0 trace receives false from PopBool.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (errorType Keeps)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g : Word} {s t start : State}
  {respond : State → Option State} {pk : List UInt8}

/-- The two nested pop frames followed by the depth store, in the
condition check's memory. -/
def falseMemory (m : Memory) (sp vm : Word) : Memory :=
  popped (beforePop m sp) (sp + 48) (vm + 288) (btcdRV64CheckErrorConditionBase + 282)

/-- The two nested calls have returned a false Boolean and nil
error to the final check. -/
def PoppedFalse (m : Memory) (sp vm g : Word) (t : State) : Prop :=
  t.pc = btcdRV64CheckErrorConditionBase + 282 ∧ t.regs 2 = sp + 208 ∧
  t.regs 27 = g ∧ t.regs 10 = 0 ∧ t.regs 11 = 0 ∧ t.regs 12 = 0 ∧
  t.mem = falseMemory m sp vm

/-- The nested frames fit in the old Step frame. A nil item makes
the linked call to PopBool return false to CheckErrorCondition. -/
theorem AtPop.empty (req : AtPop m sp vm g t)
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
    (head : SliceAt m (vm + 288) main 1 1003) (nil : SliceAt m main 0 0 0) :
    Returns p t (PoppedFalse m sp vm g) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, dest, top, thread, ptr, same⟩ := req
  dsimp only at addr dest top thread ptr same
  subst pc out
  have stored := beforePop_framed m sp
  have rsp := Spend.rvSlot (off := 48) (n := 8) read aligned (by decide) (by decide) (by decide)
  have hdr := Spend.rvSlot (off := 288) (n := 8) engine align (by decide) (by decide) (by decide)
  have field (off : Word) (fits : off.toNat + 8 ≤ 24) :=
    stored (main + off) 8 (by simpa using slot.field off.toNat 8 fits)
  have elem : SliceAt (beforePop m sp) main 0 0 0 := by
    simp (disch := decide) only [SliceAt, field]
    exact nil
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
  obtain ⟨before, u, path, ret, last, back, stack, tg, mem, no, ok, err⟩ :=
    popEmpty (r := rs) (sp := sp + 48) (stored.mapped safe pop) ex
      (safe.storeField 48 160 (by decide)) (stored.mapped nipSafe nip) nipEx
      (nipSafe.storeField 48 160 (by decide)) (write.field 48 160 (by decide))
      (read.field 48 160 (by decide)) rsp.1 (by rw [BitVec.add_assoc]; exact top) space.1
      (by rw [thread]; exact guard) (by rw [thread]; exact clear.storeField 48 160 (by decide))
      (by rw [thread, stored _ _ clear]; exact space.2.1) (engine.field 288 24 (by decide))
      hdr.1 depthAccess data first ((apart.field 288 24 (by decide)).storeField 48 160 (by decide))
      (slot.storeField 48 160 (by decide)) ptr firstPtr depth elem (by rw [dest]; decide)
  rw [dest] at mem
  exact ⟨before, u, path, ret, last, back.trans dest, stack.trans top, tg.trans thread,
    no, ok, err, mem⟩

/-- A single nil slice and the real engine and slot accesses suffice
for the final condition to observe a false Boolean with no pop error. -/
theorem AtCondition.observeFrom (req : AtCondition live m old vm main ra (r 27) t)
    (engine : Allocated p live old vm 440)
    (slot : Span p.readable main 24) (alignedItem : main.toNat % 8 = 0)
    (env : Setup p live old m) (images : CheckImages p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk)
    (clear : Clear old vm 440) (item : Clear old main 24) (free : StackClear live old) :
    CheckedArrives p t (PoppedFalse t.mem (base old) vm (r 27)) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, dest, top, thread, receiver, last, data⟩ := req
  dsimp only at addr dest top thread receiver last data
  subst pc
  obtain ⟨_, plain, head, nil, kept⟩ := data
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
    arg.empty pop.1 pop.2.1 pop.2.2.2 nip.1 nip.2.1 nip.2.2.2 write read align
      ctx.access.guard (separate (free _ _ ctx.guard ctx.apart)).1 room
      engine.1.2.1 engine.2.2.1 engine.2.1
      slot alignedItem
      (separate clear).1 (separate item).1 head nil
  exact ⟨v, path.trans (run.tail ret), result⟩

/-- The real final check on a one-item nil stack reaches the false
Boolean result. The only stores are the three saved links and depth. -/
theorem AtCondition.observe (req : AtCondition live m old vm main ra (r 27) t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : CheckImages p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk)
    (clear : Clear old vm 440) (item : Clear old main 24) (free : StackClear live old) :
    CheckedArrives p t (PoppedFalse t.mem (base old) vm (r 27)) := by
  have items := h.2.2.2.2.2.2.2.1
  exact req.observeFrom (returnedFrame h).engine
    (by simpa using items.1.2.1.field 0 24 (by decide)) items.2.2.1 env images ctx clear item free

/-- The final check sees false from the real stack pop and has
the completed engine from before the three nested calls. -/
def Observed (live : Word → Prop) (m : Memory) (old vm main ra g : Word) (t : State) : Prop :=
  ∃ heap, FinalData live m old vm main ra heap ∧ PoppedFalse heap (base old) vm g t

/-- The public invocation on the engine for an empty scriptSig and
a single OP_0 reaches the false result in CheckErrorCondition. The
only external call so far was the conversion during DropN. -/
theorem zeroObserved (ret : Returned p live respond old vm pair main alt r m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) [0])
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (stack : r 2 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (frame : DispatchStack p live old vm main)
    (drop : DropImages p live old m)
    (checks : CheckImages p live old m)
    (regions : DropLive live protect old vm main) (item : Clear old main 24)
    (size : r 11 = 1) (ra : Word) (runtime : Runtime p respond protect (invoke s ra)) :
    ∃ t, ViaConversion p protect respond (btcdRV64DropNBase + 82) 28 0x5b0457 46 (invoke s ra) t ∧
      Observed live m old vm main ra (r 27) t := by
  obtain ⟨t, path, condition⟩ := zeroCondition ret env images ctx code dispatch table stack free
    apart frame drop regions item size ra runtime
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  obtain ⟨u, run, result⟩ := condition.observe success env checks ctx clear item free
  exact ⟨u, path.append run, t.mem, condition.2.2.2.2.2.2, result⟩

end BtcLean.Impl.ISA.RV64.Execute
