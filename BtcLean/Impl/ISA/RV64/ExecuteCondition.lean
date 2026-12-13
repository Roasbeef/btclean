import BtcLean.Impl.ISA.RV64.ExecutePostDrop

/-!
  # The RV64 Step return to the execution loop

  The caller observes a done flag and a nil error. Script truth
  is tested in the next call made by the loop.

  Checked claims:
  * The two caller frames, engine and single nil slice survive
    the return to the execution loop.
  * From Execute, the linked loop calls CheckErrorCondition with
    finalScript set and the original engine pointer.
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

/-- At script completion the index is two. The stack still contains
the nil slice. The live inputs and saved caller words are present. -/
def FinalData (live : Word → Prop) (m : Memory) (old vm main ra : Word) (out : Memory) : Prop :=
  SavedCalls out (base old) vm ra ∧ Plain out vm 2 ∧
  SliceAt out (vm + 288) main 1 1003 ∧ SliceAt out main 0 0 0 ∧
  Preserved live old 296 m out

/-- The memory at Step return has the original live inputs, both
caller frames and the completed engine. -/
theorem Dropped.complete
    (req : Dropped protect (beforeDrop s.mem old vm main ra) (dropBase old) g t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (regions : DropLive live protect old vm main) (clear : Clear old vm 440)
    (item : Clear old main 24) (frame : DispatchStack p live old vm main)
    (free : StackClear live old) : FinalData live m old vm main ra (completedStep t.mem vm) := by
  have stores := completedStep_framed t.mem vm
  have keep (off : Word) (fits : off.toNat + 8 ≤ 296) :
      readLE (completedStep t.mem vm) (base old + off) 8 = readLE t.mem (base old + off) 8 :=
    stores _ _ (by simpa using (separate clear).1.flip.field off.toNat 8 fits)
  have sep := (itemEngine h).flip
  have kept (off : Word) (fits : off.toNat + 8 ≤ 24) :
      readLE (completedStep t.mem vm) (main + off) 8 = readLE t.mem (main + off) 8 :=
    stores _ _ (by simpa using sep.field off.toNat 8 fits)
  obtain ⟨head, nil⟩ := req.zero h regions clear item frame
  refine ⟨?_, (req.plain h regions clear frame).finished, finished_header head, ?_,
    (returnedFrame h).engine.preserved (req.kept h free frame regions) stores⟩
  · simp (disch := decide) only [SavedCalls, keep]
    exact req.saved regions clear item
  simp (disch := decide) only [SliceAt, kept]
  exact nil

/-- At the execution loop's return address, Step reports done and
a nil error, with the current script stack ready for the final check. -/
def StepDone (live : Word → Prop) (m : Memory) (old vm main ra g : Word) (t : State) : Prop :=
  t.pc = btcdRV64ExecuteLoopBase + 40 ∧ t.regs 2 = base old + 256 ∧ t.regs 27 = g ∧
  t.regs 10 = 1 ∧ t.regs 11 = 0 ∧ t.regs 12 = 0 ∧ FinalData live m old vm main ra t.mem

/-- For the single OP_0 case the Step continuation retires its
return to the execution loop after DropN. -/
theorem Dropped.finish
    (req : Dropped protect (beforeDrop s.mem old vm main ra) (dropBase old) (r 27) t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk)
    (regions : DropLive live protect old vm main) (clear : Clear old vm 440)
    (item : Clear old main 24) (frame : DispatchStack p live old vm main)
    (free : StackClear live old) : Returns p t (StepDone live m old vm main ra (r 27)) := by
  obtain ⟨pc, rs, out⟩ := t
  have kept := req.kept h free frame regions
  have calls := req.saved regions clear item
  have plain := req.plain h regions clear frame
  have result := req.complete h regions clear item frame free
  obtain ⟨addr, top, thread, _⟩ := req
  dsimp only at addr top thread kept calls plain result
  subst pc
  have image := images.method.after kept
  have data := returnedFrame h
  have layout := ctx.access.layout
  obtain ⟨before, u, path, ret, last, dest, stack, tg, same, done, nil, zero⟩ :=
    resumeStep image.1 image.2.1 (data.engine.apart image.2.2.1)
      (region layout.read env.read) (aligned layout.read layout.aligned)
      data.engine.1.2.1 data.engine.2.1 data.engine.2.2.1 (separate clear).1
      (top.trans (drop_top old)) calls.2.2.1 plain.1 plain.2.1 plain.2.2.1 plain.2.2.2.1
      (by simpa using calls.1)
  exact ⟨before, u, path, ret, last, dest, stack, tg.trans thread, done, nil, zero,
    same.symm ▸ result⟩

/-- The final condition call receives the original engine and a
true finalScript flag. The loop's saved link and caller are intact. -/
def AtCondition (live : Word → Prop) (m : Memory) (old vm main ra g : Word) (t : State) : Prop :=
  t.pc = btcdRV64CheckErrorConditionBase ∧ t.regs 1 = btcdRV64ExecuteLoopBase + 60 ∧
  t.regs 2 = base old + 256 ∧ t.regs 27 = g ∧ t.regs 10 = vm ∧ t.regs 11 = 1 ∧
  FinalData live m old vm main ra t.mem

/-- The linked loop discards the done flag after testing it, reloads
its receiver and invokes the final condition check. -/
theorem StepDone.check (h : StepDone live m old vm main ra g t)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk) :
    CheckedArrives p t (AtCondition live m old vm main ra g) := by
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
  exact ⟨_, .refl, rfl, rfl, top, thread, rfl, rfl, data⟩

/-- For a returned engine with an empty unlocking script and one
OP_0 locking byte, the linked Execute call reaches CheckErrorCondition
with finalScript set, one nil item and the script index at the end.
The only external transition copies the ignored error 28. -/
theorem zeroCondition (ret : Returned p live respond old vm pair main alt r m script 0 cap s)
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
    (regions : DropLive live protect old vm main) (item : Clear old main 24)
    (size : r 11 = 1) (ra : Word) (runtime : Runtime p respond protect (invoke s ra)) :
    ∃ t, ViaConversion p protect respond (btcdRV64DropNBase + 82) 28 0x5b0457 46 (invoke s ra) t ∧
      AtCondition live m old vm main ra (r 27) t := by
  obtain ⟨t, path, dropped⟩ := zeroDropped ret env images ctx code dispatch table stack free
    apart frame drop regions.original regions.link size ra runtime
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  obtain ⟨_, u, step, _, last, done⟩ :=
    dropped.finish success env images ctx regions clear item frame free
  obtain ⟨v, test, result⟩ := done.check env images ctx
  exact ⟨v, path.append ((step.tail last).trans test), result⟩

end BtcLean.Impl.ISA.RV64.Execute
