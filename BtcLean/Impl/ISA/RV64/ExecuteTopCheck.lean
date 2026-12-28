import BtcLean.Impl.ISA.RV64.ExecutePushObserve
import BtcLean.Impl.ISA.RV64.ExecutePushVerdict
import BtcLean.Impl.ISA.RV64.ExecuteTopData

/-!
  # The final stack check of btcd's engine on RV64

  Checked claims:
  * At the end of the locking script, Step drops the empty alternate stack and
    the loop calls the check of the main stack.
  * The check pops the top item and returns its Script Boolean, whether the item
    is a slice of the script or an allocated object.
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

variable {p : Permissions} {live protect : Word → Prop} {respond : State → Option State}
  {m heap : Memory} {r : Nat → Word} {old vm main ra g index buf cap next : Word}
  {bytes item : List UInt8} {d ordinal count : Nat} {t : State}

/-- Memory that keeps the slot and the bytes of the item keeps the item. -/
theorem TopItem.keep {out : Memory} (top : TopItem p protect old vm main d buf cap item heap)
    (slot : ∀ off : Word, off.toNat + 8 ≤ 24 →
      readLE out (StackPush.slot main d + off) 8 = readLE heap (StackPush.slot main d + off) 8)
    (kept : ∀ j, j < item.length → readLE out (buf + word j) 1 = readLE heap (buf + word j) 1) :
    TopItem p protect old vm main d buf cap item out :=
  { top with
    slice := ⟨(slot 0 (by decide)).trans top.slice.1, (slot 8 (by decide)).trans top.slice.2.1,
      (slot 16 (by decide)).trans top.slice.2.2⟩
    bytes := fun j hj => by
      have eq := kept j hj
      rw [readByte, readByte] at eq
      have same : out (buf + word j) = heap (buf + word j) := by
        have cut := congrArg (BitVec.setWidth 8) eq
        simpa using cut
      exact same.trans (top.bytes j hj) }

private theorem slotApart {a : Word} {k : Nat} {off : Word}
    (apart : DisjointRead a k main (24 * 1003)) (bound : i < 1003)
    (fits : off.toNat + 8 ≤ 24) :
    DisjointRead a k (StackPush.slot main i + off) 8 := by
  simpa [StackPush.slot, word] using
    (apart.field (24 * i) 24 (by omega)).field off.toNat 8 fits

/-- The conversion of the DropN error leaves the item and the engine alone. -/
theorem TopData.dropped
    (state : TopData p live protect m old vm main ra index d buf cap item heap)
    (req : Dropped protect (storeLE 8 heap (vm + 160) next) (dropBase old) g t)
    (engine : Allocated p live old vm 440) (regions : DropLive live protect old vm main)
    (clear : Clear old vm 440) (free : StackClear live old)
    (apart : DisjointRead vm 440 main (24 * 1003))
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003)) (bound : d < 1003) :
    TopData p live protect m old vm main ra index d buf cap item t.mem := by
  have keep : Preserved live old 296 m t.mem := by
    have update : Preserved live old 296 m (storeLE 8 heap (vm + 160) next) :=
      engine.preserved state.kept (Framed.write (by decide) (fun _ _ _ => rfl))
    intro a k alive outside
    have safe := (free a k alive outside).2.1.storeField 72 56 (by decide)
    exact (req.2.2.2.2.2.2.2 a k (alive.mono regions.original) safe).trans
      (update a k alive outside)
  have stack (off : Word) (fits : off.toNat + 8 ≤ 296) :
      readLE t.mem (base old + off) 8 = readLE heap (base old + off) 8 := by
    have sep := (separate clear).1.flip.storeField 160 8 (by decide)
    exact (req.stack regions fits).trans
      (DisjointRead.read_store (by simpa using sep.field off.toNat 8 fits) _ _)
  have low {b : Word} {k : Nat} (gap : DisjointRead (dispatchBase old) 472 b k) :
      DisjointRead (dropBase old) 56 b k := by
    have addr : dispatchBase old + 120 = dropBase old := by
      rw [dispatchBase, BitVec.add_assoc]
      rfl
    rw [← addr]
    exact gap.storeField 120 56 (by decide)
  have top := state.top.keep (out := t.mem) (fun off fits => by
    have alive : Span protect (StackPush.slot main d + off) 8 := by
      simpa using state.top.held.2.field off.toNat 8 fits
    exact (req.2.2.2.2.2.2.2 _ _ alive (slotApart (low array) (by omega) fits)).trans
      ((slotApart (apart.storeField 160 8 (by decide)) (by omega) fits).read_store _ _))
    (fun j hj => (req.2.2.2.2.2.2.2 _ _ (state.top.held.1.field j 1 (by omega))
      ((low state.top.stack).field j 1 (by omega))).trans
      (((state.top.engine.storeField 160 8 (by decide)).field j 1 (by omega)).read_store _ _))
  refine ⟨?_, ?_, ?_, ?_, top, keep⟩
  · simp (disch := decide) only [SavedCalls, stack]
    exact state.calls
  · simp (disch := decide) only [Plain, req.engine regions clear, DisjointRead.read_field]
    exact state.plain
  · simp (disch := decide) only [req.engine regions clear, DisjointRead.read_field]
    exact state.clean
  simp (disch := decide) only [SliceAt, BitVec.add_assoc, req.engine regions clear,
    DisjointRead.read_field]
  simpa only [SliceAt, BitVec.add_assoc] using state.header

/-- The end of the locking script leaves the item alone. -/
theorem TopData.finished
    (state : TopData p live protect m old vm main ra 1 d buf cap item heap)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440)
    (apart : DisjointRead vm 440 main (24 * 1003)) (bound : d < 1003) :
    TopData p live protect m old vm main ra 2 d buf cap item (completedStep heap vm) := by
  have stores := completedStep_framed heap vm
  have kept := engine.preserved state.kept stores
  have keep (off : Word) (fits : off.toNat + 8 ≤ 296) :
      readLE (completedStep heap vm) (base old + off) 8 = readLE heap (base old + off) 8 :=
    stores _ _ (by simpa using (separate clear).1.flip.field off.toNat 8 fits)
  refine ⟨?_, state.plain.finished, ?_, ?_, state.top.keep
    (fun off fits => stores _ _ (slotApart apart (by omega) fits))
    (fun j hj => stores _ _ (state.top.engine.field j 1 (by omega))), kept⟩
  · simp (disch := decide) only [SavedCalls, keep]
    exact state.calls
  · simp (disch := decide) only [completedStep, finishedScript, resetCounters,
      DisjointRead.read_field]
    exact state.clean
  simp (disch := decide) only [SliceAt, completedStep, finishedScript, resetCounters,
    BitVec.add_assoc, DisjointRead.read_field]
  simpa only [SliceAt, BitVec.add_assoc] using state.header

/-- After the last opcode of the locking script, the engine drops the empty
alternate stack and pops the top item. The result is the Script Boolean of the
item. -/
theorem PushAfter.observe
    (at_ : PushAfter live m old vm main ra (r 27) (r 10) 1 bytes bytes.length (r 12).toNat
      (d + 1) ordinal count t)
    (state : TopData p live protect m old vm main ra 1 d buf cap item t.mem)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) (r 10) (r 12) bytes)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440) (free : StackClear live old)
    (apart : DisjointRead vm 440 main (24 * 1003))
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (items : Span p.readable main (24 * 1003)) (first : main.toNat % 8 = 0)
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (regions : DropLive live protect old vm main) (runtime : Runtime p respond protect t)
    (size : bytes.length ≤ 10000) (bound : d + 1 ≤ 1000) :
    ∃ u heap, ViaConversion p protect respond (btcdRV64DropNBase + 82) 28 0x5c2110 46 t u ∧
      PoppedStack heap (base old) vm (r 27) d (Script.castToBool item) u ∧
      SavedCalls heap (base old) vm ra ∧ Preserved live old 296 m heap := by
  have support := frameAccess image ctx
  obtain ⟨w, run, call⟩ := at_.drop ctx env images engine size bound
  obtain ⟨a, via, dropped⟩ := call.run run
    (engine.preserved at_.kept (Framed.write (by decide) (fun _ _ _ => rfl)))
    env drop support free regions.original regions.link runtime
  have saved := state.dropped dropped engine regions clear free apart array (by omega)
  have read := region support.access.layout.read env.read
  have write := region support.access.layout.write env.write
  have align := aligned support.access.layout.read support.access.layout.aligned
  -- Step returns done to the loop.
  obtain ⟨pc, r1, m1⟩ := a
  have at1 : pc = btcdRV64EngineStepBase + 292 := dropped.1
  have top1 : r1 2 = base old := dropped.2.1.trans (drop_top old)
  have thread1 : r1 27 = r 27 := dropped.2.2.1
  dsimp only at saved
  subst pc
  have method := images.method.after saved.kept
  obtain ⟨before, ⟨pc, r2, m2⟩, path2, -, last2, dest2, top2, tg2, same2, done2, nil2, zero2⟩ :=
    resumeStep method.1 method.2.1 (engine.apart method.2.2.1) read align
      engine.1.2.1 engine.2.1 engine.2.2.1 (separate clear).1
      top1 saved.calls.2.2.1 saved.plain.1 saved.plain.2.1 saved.plain.2.2.1 saved.plain.2.2.2.1
      (by simpa using saved.calls.1)
  dsimp only at dest2 top2 tg2 same2 done2 nil2 zero2
  subst pc same2
  have final := saved.finished engine clear apart (by omega)
  -- The loop calls the check.
  have loop := images.loop.after final.kept
  have mapped := loop.1
  have ex := loop.2.1
  have receiver := final.calls.2.2.2.2
  have checked : CheckedArrives p ⟨btcdRV64ExecuteLoopBase + 40, r2, completedStep m1 vm⟩
      (fun v => v.pc = btcdRV64CheckErrorConditionBase ∧
        v.regs 1 = btcdRV64ExecuteLoopBase + 60 ∧ v.regs 2 = base old + 256 ∧
        v.regs 27 = r 27 ∧ v.regs 10 = vm ∧ v.regs 11 = 1 ∧ v.mem = completedStep m1 vm) := by
    rv_block mapped
    rw [nil2, ite_eq_right (by decide)]
    rv_block mapped
    rw [done2, ite_eq_right (by decide)]
    rv_block mapped
    rw [top2, BitVec.add_assoc, show (256 : Word) + 32 = 288 from rfl, receiver]
    refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
    exact ⟨_, .refl, rfl, rfl, top2, tg2.trans thread1, rfl, rfl, rfl⟩
  obtain ⟨⟨pc, r3, m3⟩, path3, addr, dest, top3, thread3, recv3, last3, same3⟩ := checked
  dsimp only at addr dest top3 thread3 recv3 last3 same3
  subst pc same3
  -- The check pops the item.
  have kept := final.kept
  have check := reuse free (checks.check.after kept)
  have pop := reuse free (checks.pop.after kept)
  have nip := reuse free (checks.nip.after kept)
  have room : (readLE (completedStep m1 vm) (r 27 + 16) 8).toNat < (base old).toNat := by
    rw [kept _ _ support.guard support.apart]
    exact (enough support.access.layout.write env.write support.room).2.2
  have depth : readLE (completedStep m1 vm) (vm + 296) 8 = word (d + 1) := by
    simpa [BitVec.add_assoc] using final.header.2.1
  obtain ⟨u, path4, arg⟩ :=
    toPopTop (Nat.lt_of_le_of_lt bound (by decide)) check.1 check.2.1 check.2.2.2 write align top3
      (by rw [thread3]; exact support.access.guard) (by rw [thread3]; exact room)
      engine.1.2.1 engine.2.2.1 (separate clear).1 recv3 last3 dest final.plain final.clean depth
  rw [thread3] at arg
  have low {b : Word} {k : Nat} (gap : DisjointRead (dispatchBase old) 472 b k) :
      DisjointRead (base old) 296 b k := by
    rw [← pushTop]
    exact gap.storeField 176 296 (by decide)
  have slot : (StackPush.slot main d).toNat % 8 = 0 := by
    rw [StackPush.slot, word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨before5, v, path5, -, last5, result⟩ :=
    arg.stackTop (bound.trans (by decide)) pop.1 pop.2.1 pop.2.2.2 nip.1 nip.2.1 nip.2.2.2 write
    read align
      support.access.guard (separate (free _ _ support.guard support.apart)).1 room
      engine.1.2.1 engine.2.2.1 engine.2.1
      (items.field (24 * d) 24 (by omega)) slot (separate clear).1
      ((low array).field (24 * d) 24 (by omega)) final.header final.top.slice final.top.read
      (low final.top.stack) final.top.engine final.top.small final.top.bytes
  exact ⟨v, _, via.append (((path2.tail last2).trans path3).trans (path4.trans
    (path5.tail last5))), result, final.calls, kept⟩

end BtcLean.Impl.ISA.RV64.Execute
