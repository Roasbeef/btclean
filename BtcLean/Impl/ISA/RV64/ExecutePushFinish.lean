import BtcLean.Impl.ISA.RV64.ExecutePushDrop

/-!
  # Returning from the last RV64 data push.

  At the end of the locking script Step resets the counters and
  returns done. Execute then invokes CheckErrorCondition on the
  original receiver with the entire stack still present.

  Checked claims:
  * The actual Step return reaches the Execute loop with a nil error.
  * The loop calls the final condition check on the same engine.
  * The only external response on this path is the DropN conversion.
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

variable {prior tokens : List Script.Token}
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
variable {out : Memory} {pk : List UInt8}

/-- Step returns done and nil with all items present and both
scripts complete. -/
def PushDone (p : Permissions) (live : Word → Prop) (m : Memory) (old vm main ra g data : Word)
    (n : Nat) (tokens : List Script.Token) (t : State) : Prop :=
  t.pc = btcdRV64ExecuteLoopBase + 40 ∧ t.regs 2 = base old + 256 ∧ t.regs 27 = g ∧
  t.regs 10 = 1 ∧ t.regs 11 = 0 ∧ t.regs 12 = 0 ∧
  PushData p live m old vm main ra data 2 n tokens t.mem

/-- With no P2SH marker or witness program, Step completes the
locking script and returns to the Execute loop after DropN. -/
theorem PushData.finish
    (req : PushData p live m old vm main ra data 1 n tokens t.mem)
    (addr : t.pc = btcdRV64EngineStepBase + 292) (top : t.regs 2 = base old)
    (thread : t.regs 27 = r 27)
    (engine : Allocated p live old vm 440)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk) (clear : Clear old vm 440)
    (apart : DisjointRead vm 440 main (24 * 1003)) (bound : tokens.length ≤ 1000) :
    Returns p t (PushDone p live m old vm main ra (r 27) data n tokens) := by
  obtain ⟨pc, rs, out⟩ := t
  have result := req.finished engine clear apart bound
  obtain ⟨calls, plain, _, _, _, kept⟩ := req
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

/-- The final condition check receives the completed engine and
an intact stack of the original pushes. -/
def PushCondition (p : Permissions) (live : Word → Prop) (m : Memory)
    (old vm main ra g data : Word) (n : Nat) (tokens : List Script.Token) (t : State) : Prop :=
  t.pc = btcdRV64CheckErrorConditionBase ∧ t.regs 1 = btcdRV64ExecuteLoopBase + 60 ∧
  t.regs 2 = base old + 256 ∧ t.regs 27 = g ∧ t.regs 10 = vm ∧ t.regs 11 = 1 ∧
  PushData p live m old vm main ra data 2 n tokens t.mem

/-- A successful final Step return causes the loop to reload
the receiver and call the final condition check. -/
theorem PushDone.check (h : PushDone p live m old vm main ra g data n tokens t)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk) :
    CheckedArrives p t (PushCondition p live m old vm main ra g data n tokens) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, top, thread, done, nil, _, state⟩ := h
  dsimp only at addr top thread done nil state
  subst pc
  have image := images.loop.after state.kept
  have mapped := image.1
  have ex := image.2.1
  have layout := ctx.access.layout
  have read := region layout.read env.read
  have align := aligned layout.read layout.aligned
  have saved := state.calls.2.2.2.2
  rv_block mapped
  rw [nil, ite_eq_right (by decide)]
  rv_block mapped
  rw [done, ite_eq_right (by decide)]
  rv_block mapped
  rw [top, BitVec.add_assoc, show (256 : Word) + 32 = 288 from rfl, saved]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, rfl, top, thread, rfl, rfl, state⟩

/-- From the final push on the locking script, the linked Step
passes its checks, drops the empty alternate stack, returns done
and enters CheckErrorCondition. The stack holds every payload. -/
theorem PushAfter.condition
    (state : PushAfter live m old vm main ra (r 27) (r 10) 1 bytes bytes.length
      (r 12).toNat tokens.length ordinal 0 t)
    (path : CheckedTrace p (invoke s ra) t)
    (items : PushItems p live m old main (r 10) (r 12).toNat tokens t.mem)
    (control : PushControl vm s.mem t.mem)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) (r 10) (r 12) bytes)
    (clear : Clear old vm 440) (free : StackClear live old)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (drop : DropImages p live old m) (regions : DropLive live protect old vm main)
    (occupied : Span protect main (24 * tokens.length))
    (runtime : Runtime p respond protect (invoke s ra))
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (size : bytes.length ≤ 10000) (bound : tokens.length ≤ 1000) :
    ∃ u, ViaConversion p protect respond (btcdRV64DropNBase + 82) 28 0x5b0457 46
      (invoke s ra) u ∧
      PushCondition p live m old vm main ra (r 27) (r 10) (r 12).toNat tokens u := by
  have engine := (returnedFrame h).engine
  have data := state.pushData items control h clean
  have apart := (pushStackOfReturn (.of h) env ctx free clear frame array).away
  have support := frameAccess image ctx
  obtain ⟨w, run, call⟩ := state.drop ctx env images engine size bound
  obtain ⟨a, via, dropped⟩ := call.run (path.trans run)
    (engine.preserved state.kept (Framed.write (by decide) (fun _ _ _ => rfl)))
    env drop support free regions.original regions.link runtime
  have saved := data.dropped dropped engine regions occupied clear free apart array bound
  obtain ⟨_, b, checked, _, back, done⟩ :=
    saved.finish dropped.1 (dropped.2.1.trans (drop_top old)) dropped.2.2.1
      engine env images support clear apart bound
  obtain ⟨c, test, cond⟩ := done.check env images support
  exact ⟨c, via.append ((checked.tail back).trans test), cond⟩

end BtcLean.Impl.ISA.RV64.Execute
