import BtcLean.Impl.ISA.RV64.ExecuteNopDrop
import BtcLean.Impl.ISA.RV64.ExecuteFalseReturn

/-!
  # Finishing the RV64 OP_0 OP_NOP script

  Step resumes after the unconditional drop. It ignores the returned
  error, clears the opcode counters and completes the second script.
  Execute checks and removes the sole item, an empty slice.

  Checked claims:
  * Step returns done with a nil error.
  * CheckErrorCondition observes the empty item as false.
  * Execute returns ErrEvalFalse through both linked epilogues.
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

/-- The live callers and single nil item remain intact after the
final counter resets and script index update. -/
theorem StepData.complete (data : StepData live m old vm main ra heap)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440)
    (apart : DisjointRead main 24 vm 440) :
    FinalData live m old vm main ra (completedStep heap vm) := by
  obtain ⟨calls, plain, head, nil, _, _, _, liveData⟩ := data
  have stores := completedStep_framed heap vm
  have keep (off : Word) (fits : off.toNat + 8 ≤ 296) :
      readLE (completedStep heap vm) (base old + off) 8 = readLE heap (base old + off) 8 :=
    stores _ _ (by simpa using (separate clear).1.flip.field off.toNat 8 fits)
  have sep := apart.flip
  have kept (off : Word) (fits : off.toNat + 8 ≤ 24) :
      readLE (completedStep heap vm) (main + off) 8 = readLE heap (main + off) 8 :=
    stores _ _ (by simpa using sep.field off.toNat 8 fits)
  refine ⟨?_, plain.finished, finished_header head, ?_, engine.preserved liveData stores⟩
  · simp (disch := decide) only [SavedCalls, keep]
    exact calls
  simp (disch := decide) only [SliceAt, kept]
  exact nil

/-- Any ordinary script with the single nil stack item and intact
links reports done and nil from the final Step continuation. -/
theorem StepData.finishFrom (req : StepData live m old vm main ra t.mem)
    (addr : t.pc = btcdRV64EngineStepBase + 292) (top : t.regs 2 = base old)
    (thread : t.regs 27 = r 27)
    (engine : Allocated p live old vm 440) (apart : DisjointRead main 24 vm 440)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk) (clear : Clear old vm 440) :
    Returns p t (StepDone live m old vm main ra (r 27)) := by
  obtain ⟨pc, rs, out⟩ := t
  have result := req.complete engine clear apart
  obtain ⟨calls, plain, _, _, _, _, _, kept⟩ := req
  dsimp only at addr top thread kept calls plain result
  subst pc
  have image := images.method.after kept
  have layout := ctx.access.layout
  obtain ⟨before, u, path, ret, last, dest, stack, tg, same, done, nil, zero⟩ :=
    resumeStep image.1 image.2.1 (engine.apart image.2.2.1)
      (region layout.read env.read) (aligned layout.read layout.aligned)
      engine.1.2.1 engine.2.1 engine.2.2.1 (separate clear).1
      top calls.2.2.1 plain.1 plain.2.1 plain.2.2.1 plain.2.2.2.1
      (by simpa using calls.1)
  exact ⟨before, u, path, ret, last, dest, stack, tg.trans thread, done, nil, zero,
    same.symm ▸ result⟩

/-- After DropN on a completed ordinary locking script with a
single nil item, Step returns done and nil to the execution loop. -/
theorem StepData.finish (req : StepData live m old vm main ra t.mem)
    (addr : t.pc = btcdRV64EngineStepBase + 292) (top : t.regs 2 = base old)
    (thread : t.regs 27 = r 27)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk) (clear : Clear old vm 440) :
    Returns p t (StepDone live m old vm main ra (r 27)) :=
  req.finishFrom addr top thread (returnedFrame h).engine (itemEngine h) env images ctx clear

/-- The linked condition check reads and removes the sole nil
item after the two opcodes and observes a false value. -/
theorem zeroNopObserved (ret : Returned p live respond old vm pair main alt r m script 0 cap s)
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
    (checks : CheckImages p live old m)
    (regions : DropLive live protect old vm main) (item : Clear old main 24)
    (size : r 11 = 2) (ra : Word) (runtime : Runtime p respond protect (invoke s ra)) :
    ∃ t, ViaConversion p protect respond (btcdRV64DropNBase + 82) 28 0x5b0457 46
      (invoke s ra) t ∧
      Observed live m old vm main ra (r 27) t := by
  obtain ⟨t, path, pc, top, thread, data⟩ :=
    zeroNopDropped ret env images ctx code dispatch table stack free apart frame drop
      regions item size ra runtime
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  obtain ⟨_, u, step, _, last, done⟩ := data.finish pc top thread success env images ctx clear
  obtain ⟨v, test, condition⟩ := done.check env images ctx
  obtain ⟨w, run, result⟩ := condition.observe success env checks ctx clear item free
  exact ⟨w, path.append ((step.tail last).trans (test.trans run)), v.mem,
    condition.2.2.2.2.2.2, result⟩

/-- From an engine returned for an empty scriptSig and OP_0 OP_NOP,
Execute retires a checked return to the caller with ErrEvalFalse.
Only the two error conversions during Execute are external. -/
theorem executeZeroNop {during finalLive : Word → Prop}
    (ret : Returned p live respond old vm pair main alt r m script 0 cap s)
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
    (drop : DropImages p live old m)
    (checks : CheckImages p live old m)
    (size : r 11 = 2) (ra : Word) (even : ra &&& ~~~1 = ra)
    (calls : ZeroCalls p live during finalLive respond m old vm main ra (r 27) (invoke s ra)) :
    ∃ before t, ViaErrors p during finalLive respond (invoke s ra) before ∧
      (∃ n, fetch before = some (.jalr 0 1 0, n)) ∧ CheckedStep p before t ∧
      Rejected live m old vm ra (r 27) false t := by
  obtain ⟨frame, item, regions, finish, first, second⟩ := calls
  obtain ⟨v, run, observed⟩ := zeroNopObserved ret env images ctx code dispatch table stack free
    apart frame drop checks regions item size ra first
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  obtain ⟨u, box, result⟩ :=
    observed.box success env checks drop ctx free clear finish (second v run observed)
  have layout := ctx.access.layout
  obtain ⟨before, t, tail, decoded, last, done⟩ := result.finish images drop checks
    (region layout.read env.read) (aligned layout.read layout.aligned) even
  exact ⟨before, t, ⟨v, run, box.append tail⟩, decoded, last, done⟩

end BtcLean.Impl.ISA.RV64.Execute
