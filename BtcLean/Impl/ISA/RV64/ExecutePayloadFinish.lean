import BtcLean.Impl.ISA.RV64.ExecuteNopDrop

/-!
  # The final RV64 Step return with a single payload

  After clearing the alternate stack the engine resets its counters
  and advances past the locking script. The loop sees done and nil
  and invokes the final condition check on the same engine.

  Checked claims:
  * The stores preserve the main slice, caller slots and live bytes.
  * The checked Step return and loop pass the final-script flag
    and engine pointer to CheckErrorCondition.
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
  {bytes : List UInt8} {i n : Nat}

variable {buf len capacity : Word} {token : Script.Token} {pk rest : List UInt8}
  {step u : State}

/-- The finished engine has one main stack item and the saved
caller words and protected inputs remain intact. -/
def PayloadFinal (live : Word → Prop) (m : Memory)
    (old vm main ra buf len capacity : Word) (out : Memory) : Prop :=
  SavedCalls out (base old) vm ra ∧ Plain out vm 2 ∧
  SliceAt out (vm + 288) main 1 1003 ∧ SliceAt out main buf len capacity ∧
  Preserved live old 296 m out

/-- The counter resets and script index advance preserve the
pushed slice and all live inputs and leave the script index at two. -/
theorem SingletonData.completePayload
    (data : SingletonData live m old vm main ra buf len capacity heap)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440)
    (apart : DisjointRead main 24 vm 440) :
    PayloadFinal live m old vm main ra buf len capacity (completedStep heap vm) := by
  obtain ⟨calls, plain, head, elem, _, _, _, liveData⟩ := data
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
  exact elem

/-- The checked return to the loop reports done and nil with
the single slice and saved callers still accessible. -/
def PayloadDone (live : Word → Prop) (m : Memory)
    (old vm main ra g buf len capacity : Word) (t : State) : Prop :=
  t.pc = btcdRV64ExecuteLoopBase + 40 ∧ t.regs 2 = base old + 256 ∧ t.regs 27 = g ∧
  t.regs 10 = 1 ∧ t.regs 11 = 0 ∧ t.regs 12 = 0 ∧
  PayloadFinal live m old vm main ra buf len capacity t.mem

/-- Step returns to the actual loop with the completed engine memory
and one pending slice, regardless of the earlier unlocking script. -/
theorem SingletonData.finishExact
    (req : SingletonData live m old vm main ra buf len capacity t.mem)
    (addr : t.pc = btcdRV64EngineStepBase + 292) (top : t.regs 2 = base old)
    (thread : t.regs 27 = r 27)
    (engine : Allocated p live old vm 440) (apart : DisjointRead main 24 vm 440)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk) (clear : Clear old vm 440) :
    Returns p t (fun u => PayloadDone live m old vm main ra (r 27) buf len capacity u ∧
      u.mem = completedStep t.mem vm) := by
  obtain ⟨pc, rs, out⟩ := t
  have result := req.completePayload engine clear apart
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
  exact ⟨before, u, path, ret, last,
    ⟨dest, stack, tg.trans thread, done, nil, zero, same.symm ▸ result⟩, same⟩

/-- Step resumes from DropN with one stack item and returns done
and nil after resetting the counters and finishing script two. -/
theorem SingletonData.finishPayload
    (req : SingletonData live m old vm main ra buf len capacity t.mem)
    (addr : t.pc = btcdRV64EngineStepBase + 292) (top : t.regs 2 = base old)
    (thread : t.regs 27 = r 27)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk) (clear : Clear old vm 440) :
    Returns p t (PayloadDone live m old vm main ra (r 27) buf len capacity) := by
  obtain ⟨before, u, trace, decoded, last, done, _⟩ :=
    req.finishExact addr top thread (returnedFrame h).engine (itemEngine h) env images ctx clear
  exact ⟨before, u, trace, decoded, last, done⟩

/-- The final check receives its original engine, with the last
script finished and one stack item pending. -/
def PayloadCondition (live : Word → Prop) (m : Memory)
    (old vm main ra g buf len capacity : Word) (t : State) : Prop :=
  t.pc = btcdRV64CheckErrorConditionBase ∧ t.regs 1 = btcdRV64ExecuteLoopBase + 60 ∧
  t.regs 2 = base old + 256 ∧ t.regs 27 = g ∧ t.regs 10 = vm ∧ t.regs 11 = 1 ∧
  PayloadFinal live m old vm main ra buf len capacity t.mem

/-- The condition call leaves the entire completed engine memory intact. -/
theorem PayloadDone.checkExact (h : PayloadDone live m old vm main ra g buf len capacity t)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk) :
    CheckedArrives p t (fun u =>
      PayloadCondition live m old vm main ra g buf len capacity u ∧ u.mem = t.mem) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, top, thread, done, nil, _, data⟩ := h
  dsimp only at addr top thread done nil data
  subst pc
  have image := images.loop.after data.2.2.2.2
  have mapped := image.1
  have ex := image.2.1
  have layout := ctx.access.layout
  have read := region layout.read env.read
  have align := aligned layout.read layout.aligned
  have saved := data.1.2.2.2.2
  rv_block mapped
  rw [nil, ite_eq_right (by decide)]
  rv_block mapped
  rw [done, ite_eq_right (by decide)]
  rv_block mapped
  rw [top, BitVec.add_assoc, show (256 : Word) + 32 = 288 from rfl, saved]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, ⟨rfl, rfl, top, thread, rfl, rfl, data⟩, rfl⟩

/-- The linked loop discards the done flag after testing it, reloads
its receiver and invokes the final condition check. -/
theorem PayloadDone.check (h : PayloadDone live m old vm main ra g buf len capacity t)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk) :
    CheckedArrives p t (PayloadCondition live m old vm main ra g buf len capacity) := by
  obtain ⟨u, trace, next, _⟩ := h.checkExact env images ctx
  exact ⟨u, trace, next⟩

end BtcLean.Impl.ISA.RV64.Execute
