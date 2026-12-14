import BtcLean.Impl.ISA.X86.ExecuteToPop

/-!
  # Observing the x86-64 Boolean result of OP_0

  The condition check passes the main stack to PopBool. The linked
  removal method returns the exact slice read from the last slot.
  With a nil slice, the conversion loop returns false without a load.

  Checked claims:
  * The nested removal decrements any positive depth through 1000.
  * For a singleton stack the final condition call observes the
    same slice stored by the handler and leaves depth zero.
  * An empty unlocking script followed by OP_0 reaches the false
    Boolean result with a nil pop error and the outer links intact.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp fs vm pair script cap main alt bp ra g buf len capacity : Word} {s t : State}
  {respond : State → Option State} {f : Flags} {pk : List UInt8}

/-- Both singleton and general removals preserve the links and
readable live data alongside their precise post-pop memory. -/
private def RemovedWith (live : Word → Prop) (m out : Memory)
    (old fs vm bp ra g buf len capacity : Word) (depth : Word) (t : State) : Prop :=
  t.pc = btcdAMD64PopBoolBase + 22 ∧ t.regs 4 = child old + 296 ∧
  t.regs 5 = child old + 312 ∧ t.regs 14 = g ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧
  t.regs 47 = 0 ∧ t.regs 0 = buf ∧ t.regs 3 = len ∧ t.regs 1 = capacity ∧
  t.regs 7 = 0 ∧ t.regs 6 = 0 ∧ t.mem = out ∧
  readLE t.mem (vm + 296) 8 = depth ∧
  readLE t.mem (child old + 312) 8 = child old + 368 ∧
  readLE t.mem (child old + 320) 8 = btcdAMD64CheckErrorConditionBase + 314 ∧
  readLE t.mem (child old + 368) 8 = child old + 400 ∧ Outer t.mem (child old) bp ra ∧
  Preserved live old 296 m t.mem

/-- The linked removal returns the old last slice to PopBool
and writes the remaining depth d. -/
def RemovedAt (live : Word → Prop) (m heap : Memory)
    (old fs vm bp ra g buf len capacity : Word) (d : Nat) (t : State) : Prop :=
  RemovedWith live m (poppedAt heap (child old) vm d)
    old fs vm bp ra g buf len capacity (word d) t

/-- The linked removal has returned the slice to PopBool. The
two saved callers and live reads are available for the remaining checks. -/
def Removed (live : Word → Prop) (m heap : Memory)
    (old fs vm bp ra g buf len capacity : Word) (t : State) : Prop :=
  RemovedWith live m (popped heap (child old) vm)
    old fs vm bp ra g buf len capacity 0 t

/-- The original allocation supplies the readable stack header and
top item. The nested calls remove that item with no error. -/
theorem AtNip.removeAtLength {sigSize : Word} {d : Nat}
    (req : AtNip heap (child old) fs vm (r 14) t)
    (outer : Outer heap (child old) bp ra)
    (head : SliceAt heap (vm + 288) main (word (d + 1)) 1003)
    (elem : SliceAt heap (StackPush.slot main d) buf len capacity)
    (kept : Preserved live old 296 m heap) (bound : d < 1000)
    (h : Success p live old fs vm pair m r script sigSize cap main alt s)
    (env : Setup p live old m) (images : CheckImages p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk) (clear : Clear old vm 440)
    (item : DisjointRead (StackPush.slot main d) 24 (child old) 440) (free : StackClear live old) :
    Returns p t (RemovedAt live m heap old fs vm bp ra (r 14) buf len capacity d) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, base, thread, seg, lo, hi, ptr, idx, mem⟩ := req
  dsimp only at addr top base thread seg lo hi ptr idx mem
  subst pc out tls
  have engine := (returnedFrame h).engine
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, items, _, _⟩ := h
  have array : UserSpan p.readable (StackPush.slot main d) 24 := by
    exact items.1.2.1.field (24 * d) 24 (by omega)
  have image := images.nip.after kept
  have write := region ctx.access.layout.write env.write
  have read := region ctx.access.layout.read env.read
  have safe := separate (free _ _ image.2.2.1 image.2.2.2)
  have stores := toNip_framed heap (child old)
  have guard := stores _ _ (separate (free _ _ ctx.guard ctx.apart))
  have apart := separate clear
  have keep {a : Word} {k : Nat} (gap : DisjointRead (child old) 440 a k)
      (off : Word) (fits : off.toNat + 8 ≤ k) :
      readLE (popStores (conditionStores heap (child old)) (child old)) (a + off) 8 =
        readLE heap (a + off) 8 := stores _ _ (by simpa using gap.field off.toNat 8 fits)
  obtain ⟨before, u, run, decoded, last, dest, stack, bp', g, segment, low, high, same,
    arg, size, cap', nil, zero⟩ :=
    nipAt (f := flags) (fs := fs) (stores.mapped safe image.1) image.2.1 safe
      (engine.apart image.2.2.1) write read engine.1.2.1 engine.2.1 array apart item top base
      (by rw [thread]; exact ctx.access.guard)
      (by rw [thread, guard, kept _ _ ctx.guard ctx.apart]; exact enough write ctx.room (by decide))
      ptr idx (buf := buf) (len := len) (cap := capacity)
      (by simp (disch := decide) only [SliceAt, BitVec.add_assoc, keep apart]
          simpa only [SliceAt, BitVec.add_assoc] using head) bound
      (by simp (disch := decide) only [SliceAt, keep item.flip]; exact elem)
      (Scan.read_eight _ _ _)
  refine ⟨before, u, run, decoded, last, dest, stack, bp', g.trans thread, segment,
    low.trans lo, high.trans hi, arg, size, cap', nil, zero, same, ?_⟩
  obtain ⟨base', link, saved, outer'⟩ := poppedAt_links d apart outer
  rw [same]
  exact ⟨Scan.read_eight _ _ _, base', link, saved, outer', poppedAt_kept d free engine kept⟩

/-- The original allocation supplies the readable stack header and
top item. The nested calls remove that item with no error. -/
theorem AtNip.removeAt {d : Nat}
    (req : AtNip heap (child old) fs vm (r 14) t)
    (outer : Outer heap (child old) bp ra)
    (head : SliceAt heap (vm + 288) main (word (d + 1)) 1003)
    (elem : SliceAt heap (StackPush.slot main d) buf len capacity)
    (kept : Preserved live old 296 m heap) (bound : d < 1000)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : CheckImages p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk) (clear : Clear old vm 440)
    (item : DisjointRead (StackPush.slot main d) 24 (child old) 440) (free : StackClear live old) :
    Returns p t (RemovedAt live m heap old fs vm bp ra (r 14) buf len capacity d) :=
  req.removeAtLength outer head elem kept bound h env images ctx clear item free

/-- The original allocation supplies the readable stack header and
item. The nested calls return that item with no error and depth zero. -/
theorem AtNip.remove (req : AtNip heap (child old) fs vm (r 14) t)
    (data : FinalData live m old vm main bp ra buf len capacity heap)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : CheckImages p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk) (clear : Clear old vm 440)
    (item : DisjointRead main 24 (child old) 440) (free : StackClear live old) :
    Returns p t (Removed live m heap old fs vm bp ra (r 14) buf len capacity) := by
  obtain ⟨outer, _, head, elem, kept⟩ := data
  have same : StackPush.slot main 0 = main := by simp [StackPush.slot, word]
  exact req.removeAt (d := 0) outer head (by rw [same]; exact elem) kept (by decide)
    h env images ctx clear (by rw [same]; exact item) free

/-- A final condition call with one item reaches the PopBool
continuation with the exact slice that occupied the top slot. -/
theorem AtCondition.remove (req : AtCondition live m old fs vm main bp ra (r 14) buf len capacity t)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : CheckImages p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk) (clear : Clear old vm 440)
    (item : DisjointRead main 24 (child old) 440) (free : StackClear live old) :
    CheckedArrives p t (Removed live m t.mem old fs vm bp ra (r 14) buf len capacity) := by
  obtain ⟨initial, a, path, pop⟩ := req.toPop env images ctx (returnedFrame h).engine clear free
  obtain ⟨_, _, _, _, _, _, _, _, _, data⟩ := req
  have kept := data.2.2.2.2
  obtain ⟨_, b, run, call⟩ := pop.toNip env images ctx free kept
  obtain ⟨_, u, tail, _, last, result⟩ := call.remove data h env images ctx clear item free
  exact ⟨initial, u, path.trans (run.trans (tail.tail last)), result⟩

/-- PopBool returns a result bit with nil error, leaving depth d
and the links needed for the final return. -/
def ObservedAt (live : Word → Prop) (m : Memory) (old fs vm bp ra g value : Word)
    (d : Nat) (t : State) : Prop :=
  t.pc = btcdAMD64CheckErrorConditionBase + 314 ∧ t.regs 4 = child old + 328 ∧
  t.regs 5 = child old + 368 ∧ t.regs 14 = g ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧
  t.regs 47 = 0 ∧ t.regs 0 = value ∧ t.regs 3 = 0 ∧ t.regs 1 = 0 ∧
  readLE t.mem (vm + 296) 8 = word d ∧ readLE t.mem (child old + 368) 8 = child old + 400 ∧
  Outer t.mem (child old) bp ra ∧ Preserved live old 296 m t.mem

/-- After PopBool the condition check has the result bit and a nil
error. The saved caller chain remains available for the final return. -/
def Observed (live : Word → Prop) (m : Memory) (old fs vm bp ra g value : Word)
    (t : State) : Prop :=
  ObservedAt live m old fs vm bp ra g value 0 t

/-- The linked Boolean pop returns false for a nil item without
reading through its nil data pointer. -/
theorem Removed.empty (req : Removed live m heap old fs vm bp ra (r 14) 0 0 0 t)
    (env : Setup p live old m) (images : CheckImages p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk) :
    Returns p t (Observed live m old fs vm bp ra (r 14) 0) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, _, thread, seg, lo, hi, _, size, _, nil, _, _, depth, base,
    link, caller, outer, kept⟩ := req
  dsimp only at addr top thread seg lo hi size nil depth base link caller outer kept
  subst pc tls
  have image := images.pop.after kept
  obtain ⟨before, u, run, decoded, last, dest, stack, base', tg, segment, l, h, same,
    value, err, obj⟩ :=
    leavePopEmpty (f := flags) (fs := fs) image.1 image.2.1 (region ctx.access.layout.read env.read)
      top base link nil size
  refine ⟨before, u, run, decoded, last, dest, stack, base', tg.trans thread, segment,
    l.trans lo, h.trans hi, value, err, obj, ?_⟩
  rw [same]
  exact ⟨depth, caller, outer, kept⟩

/-- From the public Execute call on one OP_0, the final condition
check receives false from PopBool. Only the mapped copy of error 28
has occurred outside the checked client instructions. -/
theorem zeroObserved (ret : Returned p live respond old fs vm pair main alt r f m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) [0])
    (code : DispatchImages p live old m)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (item : DisjointRead main 24 (child old) 440) (drop : DropImages p live old m)
    (checks : CheckImages p live old m) (regions : DropLive live protect old vm main)
    (size : r 3 = 1) (ra : Word) (runtime : Runtime p respond protect (invoke s ra)) :
    ∃ u, ViaConversion p protect respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 (invoke s ra) u ∧
      Observed live m old fs vm (r 5) ra (r 14) 0 u := by
  obtain ⟨t, path, req⟩ := zeroCondition ret env images ctx code stack free apart item drop
    regions size ra runtime
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  obtain ⟨_, u, run, removed⟩ := req.remove success env checks ctx clear item free
  obtain ⟨_, v, tail, _, last, result⟩ := removed.empty env checks ctx
  exact ⟨v, path.append (run.trans (tail.tail last)), result⟩

end BtcLean.Impl.ISA.X86.Execute
