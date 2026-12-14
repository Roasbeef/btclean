import BtcLean.Impl.ISA.RV64.ExecuteNopReturn
import BtcLean.Impl.ISA.RV64.ExecuteCondition

/-!
  # Dropping the alternate stack after OP_NOP on RV64

  The second Step still sees a single empty operand and no alternate
  items. It reaches the end of the locking script and calls DropN
  with count zero, which takes the linked error conversion path.

  Checked claims:
  * Step advances the opcode index to two and calls DropN.
  * The linked drop and successful runtime conversion preserve the
    caller words, current engine fields and first operand.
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

open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

/-- After OP_NOP, the stack limit check and the end of the script
lead to DropN with zero count and opcode index two. -/
theorem AfterNop.drop (req : AfterNop live m heap old vm main ra (r 27) t)
    (idx : readLE t.mem (vm + 160) 8 = 1) (nil : readLE t.mem (vm + 248) 8 = 0)
    (cursor : signed32 (readLE t.mem (vm + 204) 4) = 2) (size : readLE t.mem (vm + 184) 8 = 2)
    (engine : Allocated p live old vm 440) (env : Setup p live old m)
    (images : Images p live old m) (ctx : Parsing p live m old (r 27) (r 10) pk) :
    CheckedArrives p t (DropAt t.mem (base old) vm (r 27) 2) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, top, thread, success, _, _, _, calls, _, head, _, alt, depth, _, kept⟩ := req
  dsimp only at addr top thread success calls head alt depth kept idx nil cursor size ⊢
  subst pc
  have layout := ctx.access.layout
  have method := images.method.after kept
  have one : readLE out (vm + 296) 8 = 1 := by simpa [BitVec.add_assoc] using head.2.1
  obtain ⟨⟨pc, a, mem⟩, run, ready, stack, tg, receiver, same⟩ :=
    stackLimit method.1 method.2.1 (region layout.read env.read)
      (aligned layout.read layout.aligned) engine.1.2.1 engine.2.2.1
      top success calls.2.2.1 one alt
  dsimp only at ready stack tg receiver same
  subst pc mem
  obtain ⟨u, path, done⟩ :=
    terminalDone method.1 method.2.1 (engine.apart method.2.2.1)
      engine.1.2.1 engine.2.1 engine.2.2.1 receiver idx nil
      (by rw [cursor, size]; rfl) depth alt
  rw [stack, tg, thread] at done
  exact ⟨u, run.trans path, done⟩

/-- The opcode index update, DropN and its conversion preserve
the data used by Step to finish and check the locking script. -/
theorem SingletonData.dropped {buf len capacity next : Word}
    (data : SingletonData live m old vm main ra buf len capacity heap)
    (req : Dropped protect (storeLE 8 heap (vm + 160) next) (dropBase old) g t)
    (engine : Allocated p live old vm 440) (regions : DropLive live protect old vm main)
    (clear : Clear old vm 440) (item : Clear old main 24)
    (apart : DisjointRead main 24 vm 440) (free : StackClear live old) :
    SingletonData live m old vm main ra buf len capacity t.mem := by
  obtain ⟨calls, plain, head, elem, alt, depth, minimal, kept⟩ := data
  have update : Preserved live old 296 m (storeLE 8 heap (vm + 160) next) :=
    engine.preserved kept (Framed.write (by decide) (fun _ _ _ => rfl))
  have stack (off : Word) (fits : off.toNat + 8 ≤ 296) :
      readLE t.mem (base old + off) 8 = readLE heap (base old + off) 8 := by
    have sep := (separate clear).1.flip.storeField 160 8 (by decide)
    exact (req.stack regions fits).trans
      (DisjointRead.read_store (by simpa using sep.field off.toNat 8 fits) _ _)
  have first (off : Word) (fits : off.toNat + 8 ≤ 24) :
      readLE t.mem (main + off) 8 = readLE heap (main + off) 8 := by
    have sep := apart.flip.storeField 160 8 (by decide)
    exact (req.item regions item fits).trans
      (DisjointRead.read_store (by simpa using sep.field off.toNat 8 fits) _ _)
  unfold SingletonData
  simp (disch := decide) only [SavedCalls, Plain, SliceAt, BitVec.add_assoc, stack, first,
    req.engine regions clear, DisjointRead.read_field]
  refine ⟨calls, plain, ?_, elem, alt, depth, minimal, ?_⟩
  · simpa only [SliceAt, BitVec.add_assoc] using head
  intro a n alive outside
  have safe := (free a n alive outside).2.1.storeField 72 56 (by decide)
  exact (req.2.2.2.2.2.2.2 a n (alive.mono regions.original) safe).trans
    (update a n alive outside)

/-- The nil operand and callers survive the index update, DropN
and the conversion of its ignored error. -/
theorem StepData.dropped {next : Word} (data : StepData live m old vm main ra heap)
    (req : Dropped protect (storeLE 8 heap (vm + 160) next) (dropBase old) g t)
    (engine : Allocated p live old vm 440) (regions : DropLive live protect old vm main)
    (clear : Clear old vm 440) (item : Clear old main 24)
    (apart : DisjointRead main 24 vm 440) (free : StackClear live old) :
    StepData live m old vm main ra t.mem :=
  SingletonData.dropped data req engine regions clear item apart free

/-- Execute runs both opcodes and the unconditional alternate
stack drop, reaching the continuation after a single conversion
with a nil first operand and the caller links intact. -/
theorem zeroNopDropped (ret : Returned p live respond old vm pair main alt r m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) [0, 97])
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
    (regions : DropLive live protect old vm main) (item : Clear old main 24)
    (size : r 11 = 2) (ra : Word) (runtime : Runtime p respond protect (invoke s ra)) :
    ∃ t, ViaConversion p protect respond (btcdRV64DropNBase + 82) 28 0x5b0457 46
      (invoke s ra) t ∧
      t.pc = btcdRV64EngineStepBase + 292 ∧ t.regs 2 = base old ∧ t.regs 27 = r 27 ∧
      StepData live m old vm main ra t.mem := by
  obtain ⟨t, run, req, idx, nil, cursor, len⟩ :=
    zeroNop ret env images ctx code dispatch table stack free apart frame item size ra
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  have engine := (returnedFrame success).engine
  obtain ⟨u, path, call⟩ := req.drop idx nil cursor len engine env images ctx
  obtain ⟨_, _, _, _, _, _, _, data⟩ := req
  have kept : Preserved live old 296 m (storeLE 8 t.mem (vm + 160) 2) :=
    engine.preserved data.2.2.2.2.2.2.2 (Framed.write (by decide) (fun _ _ _ => rfl))
  obtain ⟨v, trace, dropped⟩ := call.run (run.trans path) kept env drop ctx free
    regions.original regions.link runtime
  exact ⟨v, trace, dropped.1, dropped.2.1.trans (drop_top old), dropped.2.2.1,
    StepData.dropped data dropped engine regions clear item (itemEngine success) free⟩

end BtcLean.Impl.ISA.RV64.Execute
