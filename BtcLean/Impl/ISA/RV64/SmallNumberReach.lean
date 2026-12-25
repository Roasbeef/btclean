import BtcLean.Impl.ISA.RV64.ExecuteHandlerFrame
import BtcLean.Impl.ISA.RV64.ExecuteHashStep
import BtcLean.Impl.ISA.RV64.SmallNumberCall
import BtcLean.Impl.ISA.SameStore

/-!
  # Step up to the push of OP_1 on RV64

  The locking script of a Taproot output starts with OP_1. Step reads the
  opcode, does not charge it and calls the dispatcher, which calls PushInt.

  Checked claims:
  * At an OP_1 byte in the active script, Step reaches PushInt with the main
    stack and the number one.
  * The callers' frames and the engine are ready for the next opcode, and the
    count of the charged opcodes is unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {old vm pair main ra data capacity index g : Word} {bytes : List UInt8}
  {d pos ordinal count : Nat} {step s : State}

/-- The state at the first instruction of PushInt for OP_1. -/
def OneCall (sp vm g : Word) (t : State) : Prop :=
  t.pc = btcdRV64PushIntBase ∧ t.regs 1 = btcdRV64DispatchOpcodeBase + 482 ∧
  t.regs 2 = sp ∧ t.regs 27 = g ∧ t.regs 10 = vm + 288 ∧ t.regs 11 = 1

/-- The number that the count of charged opcodes returns to. -/
theorem uncharged (count : Nat) : word (count + (2 ^ 64 - 1) + 1) = word count := by
  rw [show count + (2 ^ 64 - 1) + 1 = count + 2 ^ 64 by omega, word, word, BitVec.ofNat_add]
  simp

/-- At an OP_1 byte in the active script, Step reaches PushInt. -/
theorem PushReady.one
    (ready : PushReady live m old vm main ra (r 27) data index bytes pos capacity.toNat
      d ordinal count step)
    (valid : ScriptIndex index)
    (held : LoopObjects p live old vm pair main)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) data capacity bytes)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (clear : NewEngine.Clear old vm 440) (free : StackClear live old)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (bound : d ≤ 1000) (small : bytes.length ≤ 10000)
    (inside : pos < bytes.length) (byte : bytes[pos] = 81) :
    CheckedArrives p step (fun w => OneCall (dispatchBase old) vm (r 27) w ∧
      HandlerFrame p live m old vm main ra (r 27) data index bytes pos capacity.toNat d
        ordinal (count + (2 ^ 64 - 1)) step w) := by
  have parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) =
      some (⟨81, []⟩, bytes.drop (pos + 1)) := by
    rw [byte]
    rfl
  obtain ⟨t, path, layout, h, method, active, outside, room, records, fields⟩ :=
    ready.readHandler valid held env images image ctx code dispatch clear free frame array
      bound small inside parsed
  have engine := held.engine
  have upper : dispatchBase old + 104 + 72 = base old := by
    rw [BitVec.add_assoc, ← pushTop]
    rfl
  have below : (dispatchBase old + 104).toNat < (base old).toNat := by
    have := h.write.1
    rw [← pushTop, BitVec.toNat_add, BitVec.toNat_add]
    norm_num
    omega
  have script := pushApart (frame.outside _ _ ctx.backing ctx.outside.1) (free _ _ ctx.backing
    ctx.outside.1)
  have stepRoom : (readLE step.mem (r 27 + 16) 8).toNat < (dispatchBase old + 104).toNat := by
    rw [ready.kept _ _ image.guard image.apart]
    exact dispatchRoom ctx.access.layout.write image.room
  have code' := code.after ready.kept
  obtain ⟨u, run, pc, link, top, thread, self, rec, raw, len, cap, mem, value, -⟩ :=
    path.dispatch layout inside ctx.fits ctx.limit parsed code'.1 code.2.1
      (by simpa using (pushApart (frame.outside _ _ code'.2.2.1 code'.2.2.2)
        (free _ _ code'.2.2.1 code'.2.2.2)).storeField 104 104 (by decide))
      (by simpa using h.write.field 104 104 (by decide))
      (by have := h.align; have := h.write.1; rw [BitVec.toNat_add]; norm_num; omega)
      upper (stepRoom.trans below) (engine.apart image.guard) (by
        rw [Next.frame, ← pushTop, BitVec.add_assoc]
        exact outside.storeField 72 8 (by decide))
      (by simpa using h.clear.storeField 104 104 (by decide))
      table (by simpa using records.storeField 104 104 (by decide))
      (by simpa using script.storeField 104 104 (by decide))
      ready.fields.2.2.1 ready.fields.2.2.2.1 ready.fields.2.2.2.2.1 (by decide) (by decide)
  have image1 := run.mapped active dispatch.2.1.2
  have stores := opcodeStores_framed t.mem (dispatchBase old + 104)
    (btcdRV64EngineStepBase + 214) (u.regs 12)
  have guard1 : readLE u.mem (r 27 + 16) 8 = readLE t.mem (r 27 + 16) 8 := by
    rw [mem]
    exact stores _ _ (by simpa using outside.storeField 104 104 (by decide))
  obtain ⟨⟨_, r1, m1⟩, run1, pc1, top1, thread1, self1, rec1, -, -, -, mem1⟩ :=
    dispatchEntry (r := u.regs) (m := u.mem) image1 dispatch.2.1
      (by simpa using (pushApart (frame.outside _ _ dispatch.2.2.1 dispatch.2.2.2)
        (free _ _ dispatch.2.2.1 dispatch.2.2.2)).storeField 0 136 (by decide))
      frame.write frame.aligned top (by rw [thread]; exact layout.guard)
      (by rw [thread, guard1]; exact room)
  dsimp only at pc1 top1 thread1 self1 rec1 mem1
  subst pc1
  have image2 := run1.mapped image1 dispatch.2.1.2
  have value1 : readLE m1 (r1 11) 1 = 81 := by
    rw [rec1, mem1, dispatchStores_framed _ _ _ _ _ _ ?_, value]
    · rfl
    rw [rec]
    exact recordApart (by simpa using records.storeField 0 136 (by decide)) _
  obtain ⟨w, run2, pc2, link2, top2, thread2, self2, arg2, mem2⟩ :=
    selectOne image2 dispatch.2.1 (by rw [rec1, rec]; exact recordAccess table _) value1
      (by rw [self1, self]; exact ⟨Nat.mod_one _, by simpa using h.engine.field 0 1 (by decide)⟩)
  have start : (⟨btcdRV64DispatchOpcodeBase, u.regs, u.mem⟩ : State) = u := by rw [← pc]
  rw [start] at run1
  refine ⟨w, path.trace.trans (run.trans (run1.trans run2)),
    ⟨pc2, link2, top2.trans top1, thread2.trans (thread1.trans thread), ?_, arg2⟩,
    path.handlerFrame ready rfl ?_ env image ctx layout engine clear free frame h array⟩
  · rw [self2, self1, self]
  have empty : u.regs 12 = 0 := raw.trans rfl
  rw [mem2, mem1, link, empty, mem, empty, hashMemory, dupCharged, uncharged, store_same]
  rw [opcodeStores_framed _ _ _ _ _ _ (by
    simpa using (h.clear.storeField 104 104 (by decide)).field 376 8 (by decide))]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, charged, -⟩ := path
  exact charged

end BtcLean.Impl.ISA.RV64.Execute
