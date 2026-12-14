import BtcLean.Impl.ISA.RV64.EngineBytes

/-!
  # Both RV64 stack allocations from the parsed script array

  The first stack must be live during allocation of the second.
  In each case the constructor chooses the capacity and installs
  the pointer it receives from the allocator.

  Checked claims:
  * The script assignment reaches the first stack request.
  * The first allocation installs the main stack and reaches the
    alternate stack request.
  * Both allocations reach the witness flag check. With WITNESS
    off the constructor then reaches the tokenizer setup.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {respond : State → Option State} {sp vm pair script len cap main alt : Word} {s : State}

/-- The model after assigning the parsed script array. -/
def scriptsModel (vm pair len : Word) (r : Nat → Word) : Memory :=
  assigned (fields (fun _ => 0) vm r) vm pair len

/-- The model after installing the main stack. -/
def mainModel (vm pair len : Word) (r : Nat → Word) (main : Word) : Memory :=
  stackStores (scriptsModel vm pair len r) vm 288 main 1003

/-- The model after installing both stacks. -/
def stacksModel (vm pair len : Word) (r : Nat → Word) (main alt : Word) : Memory :=
  stackStores (mainModel vm pair len r main) vm 320 alt 1000

/-- The flags in the completed stack model still come from the
constructor's low 32 argument bits. -/
theorem stacksModel_flags (vm pair len : Word) (r : Nat → Word) (main alt : Word) :
    readLE (stacksModel vm pair len r main alt) vm 4 = ((r 15).truncate 32).zeroExtend 64 := by
  suffices h : readLE (stacksModel vm pair len r main alt) (vm + 0) 4 =
      readLE (fields (fun _ => 0) vm r) (vm + 0) 4 by
    simpa using h.trans (by simpa using fields_flags (fun _ => 0) vm r :
      readLE (fields (fun _ => 0) vm r) (vm + 0) 4 = ((r 15).truncate 32).zeroExtend 64)
  unfold stacksModel mainModel stackStores scriptsModel assigned
  split <;> simp (disch := decide) only [DisjointRead.read_field]

/-- The first stack request retains the given model of the assigned engine. -/
def AtMainWith (model : Memory) (p : Permissions) (live : Word → Prop) (sp vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap : Word) (s : State) : Prop :=
  StackCall p sp (r 27) (btcdRV64NewEngineBase + 1096) 1003 s ∧
  FrameData p live sp vm pair m r script len cap model s.mem

/-- The first stack request has the assigned scripts, the original
caller slots and the chosen script index. -/
def AtMain (p : Permissions) (live : Word → Prop) (sp vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap : Word) (s : State) : Prop :=
  AtMainWith (scriptsModel vm pair len r)
    p live sp vm pair m r script len cap s

/-- Given the checked assignment from a parsed pair, the main
stack request retains the assigned model when MINIMALDATA is off. -/
theorem FrameData.toMain {model : Memory}
    (frame : FrameData p live sp vm pair m r script len cap model s.mem)
    (env : Setup p live sp m) (support : StackSetup p live sp m)
    (g : s.regs 27 = r 27)
    (minimal : readLE (assigned s.mem vm pair len) vm 4 &&& 256 = 0)
    (written : CheckedArrives p s (fun t =>
      t.pc = btcdRV64NewEngineBase + 1056 ∧ t.regs 2 = sp ∧ t.regs 27 = s.regs 27 ∧
      t.regs 13 = vm ∧ t.mem = assigned s.mem vm pair len)) :
    CheckedArrives p s (AtMainWith (assigned model vm pair len) p live sp vm pair m r
      script len cap) := by
  obtain ⟨⟨pc, regs, out⟩, trace, dest, top, thread, ptr, mem⟩ := written
  have engine := frame.engine
  dsimp only at dest top thread ptr mem
  subst pc out
  have data := frame.written (assigned_framed s.mem vm pair len) (frame.bytes.assign pair len)
  have loaded := (env.after data.kept).engine
  have flag : DataAccess p.readable vm 4 := by
    simpa using Spend.rvSlot (off := 0) (n := 4) engine.1.2.1 engine.2.2.1
      (by decide) (by decide) (by decide)
  obtain ⟨t, run, call, same⟩ := requestMain (support.after data.kept) loaded.1 loaded.2.1 flag
    minimal top (thread.trans g) ptr
  exact ⟨t, trace.trans run, call, by rw [same]; exact data⟩

/-- After script assignment the constructor requests its main stack
when MINIMALDATA is off. -/
theorem Parsed.toMain (h : Parsed p live sp vm pair m r script len cap s)
    (env : Setup p live sp m) (support : StackSetup p live sp m)
    (minimal : ((r 15).truncate 32).zeroExtend 64 &&& 256 = 0) :
    CheckedArrives p s (AtMain p live sp vm pair m r script len cap) := by
  obtain ⟨pc, rs, heap⟩ := s
  have addr : pc = btcdRV64NewEngineBase + 1006 := h.pc
  subst pc
  have ready := env.after h.kept
  have image := ready.engine
  have engine := h.engine
  refine h.frame.toMain (s := ⟨_, rs, heap⟩) env support h.thread ?_
    (assign image.1 image.2.1 (engine.apart image.2.2.1) (engine.apart env.protectedFlag)
      env.flag ready.disabled env.read env.aligned engine.1.2.1 engine.2.1 engine.2.2.1 h.vmSlot
      h.initialized h.top h.sigLen h.size h.base)
  rw [(assigned_fields h.initialized pair len).2.2]
  exact minimal

/-- The second stack request retains the engine model and the first allocation. -/
def AtAltWith (model : Memory) (p : Permissions) (live : Word → Prop) (sp vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap main : Word) (s : State) : Prop :=
  StackCall p sp (r 27) (btcdRV64NewEngineBase + 1160) 1000 s ∧
  Allocated p (roots live vm pair) sp main (24 * 1003) ∧
  FrameData p live sp vm pair m r script len cap model s.mem

/-- The second stack request points at an engine with the first
stack installed. -/
def AtAlt (p : Permissions) (live : Word → Prop) (sp vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap main : Word) (s : State) : Prop :=
  AtAltWith (mainModel vm pair len r main)
    p live sp vm pair m r script len cap main s

/-- The main stack response installs the pointer in the current
engine model and reaches the alternate stack request. -/
theorem AtMainWith.toAlt {model : Memory}
    (h : AtMainWith model p live sp vm pair m r script len cap s)
    (env : Setup p live sp m) (support : StackSetup p live sp m)
    (runtime : StackRuntime p (roots live vm pair) respond s sp (r 27)
      (btcdRV64NewEngineBase + 1096) 1003) :
    ∃ main t, ViaStack p (roots live vm pair) respond sp (r 27)
        (btcdRV64NewEngineBase + 1096) 1003 main s t ∧
      AtAltWith (stackStores model vm 288 main 1003) p live sp vm pair m r
        script len cap main t := by
  obtain ⟨call, data⟩ := h
  obtain ⟨⟨pc, rs, heap⟩, answer, back, storage⟩ := runtime s .refl call
  have dest : pc = btcdRV64NewEngineBase + 1096 := back.1.trans call.2.1
  subst pc
  have pos : rs 2 = sp := back.2.1.trans call.2.2.1
  have g : rs 27 = r 27 := back.2.2.1.trans call.2.2.2.1
  have now := data.afterCall env.frame back.2.2.2
  have ready := env.after now.kept
  have image := ready.engine
  have engine := now.engine
  obtain ⟨⟨pc, regs, out⟩, trace, dest, top, thread, _, mem⟩ :=
    installMain image.1 image.2.1 (engine.apart image.2.2.1) (engine.apart env.protectedFlag)
      env.flag ready.disabled env.read env.aligned engine.2.1 engine.2.2.1 now.vmSlot pos
  dsimp only at dest top thread mem
  subst pc out
  have set := now.written (stackStores_framed heap vm 288 (rs 10) 1003 (by decide))
    (now.bytes.stack 288 (rs 10) 1003)
  have loaded := (env.after set.kept).engine
  obtain ⟨t, run, req, same⟩ := requestAlt (support.after set.kept) loaded.1 loaded.2.1 top
    (thread.trans g)
  exact ⟨rs 10, t, ⟨s, _, .refl, call, answer, back, rfl, storage, trace.trans run⟩,
    req, storage, by rw [same]; exact set⟩

/-- Returning from the main stack allocation installs its pointer
and requests a separate alternate stack. -/
theorem AtMain.toAlt (h : AtMain p live sp vm pair m r script len cap s)
    (env : Setup p live sp m) (support : StackSetup p live sp m)
    (runtime : StackRuntime p (roots live vm pair) respond s sp (r 27)
      (btcdRV64NewEngineBase + 1096) 1003) :
    ∃ main t, ViaStack p (roots live vm pair) respond sp (r 27)
        (btcdRV64NewEngineBase + 1096) 1003 main s t ∧
      AtAlt p live sp vm pair m r script len cap main t :=
  AtMainWith.toAlt h env support runtime

/-- Both stack allocations and the supplied model are live at tokenizer entry. -/
def AtTokenizerWith (model : Memory) (p : Permissions) (live : Word → Prop) (sp vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap main alt : Word) (s : State) : Prop :=
  s.pc = btcdRV64NewEngineBase + 1284 ∧ s.regs 2 = sp ∧ s.regs 27 = r 27 ∧
  s.regs 5 = vm ∧ Allocated p (roots live vm pair) sp main (24 * 1003) ∧
  Allocated p (withObject (roots live vm pair) main (24 * 1003)) sp alt (24 * 1000) ∧
  FrameData p live sp vm pair m r script len cap model s.mem

/-- With the script slice and both stack headers installed, the
constructor is ready to initialize its tokenizer. -/
def AtTokenizer (p : Permissions) (live : Word → Prop) (sp vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap main alt : Word) (s : State) : Prop :=
  AtTokenizerWith (stacksModel vm pair len r main alt)
    p live sp vm pair m r script len cap main alt s

/-- Both stacks are installed at the witness flag check. -/
def AtWitnessWith (model : Memory) (p : Permissions) (live : Word → Prop) (sp vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap main alt : Word) (s : State) : Prop :=
  s.pc = btcdRV64NewEngineBase + 1206 ∧ s.regs 2 = sp ∧ s.regs 27 = r 27 ∧
  s.regs 5 = vm ∧ Allocated p (roots live vm pair) sp main (24 * 1003) ∧
  Allocated p (withObject (roots live vm pair) main (24 * 1003)) sp alt (24 * 1000) ∧
  FrameData p live sp vm pair m r script len cap model s.mem

/-- Installing the alternate stack reaches the witness flag check
regardless of whether the constructor will call the helper. -/
theorem AtAltWith.toWitness {model : Memory}
    (h : AtAltWith model p live sp vm pair m r script len cap main s)
    (env : Setup p live sp m)
    (runtime : StackRuntime p (withObject (roots live vm pair) main (24 * 1003))
      respond s sp (r 27) (btcdRV64NewEngineBase + 1160) 1000) :
    ∃ alt t, ViaStack p (withObject (roots live vm pair) main (24 * 1003)) respond sp (r 27)
        (btcdRV64NewEngineBase + 1160) 1000 alt s t ∧
      AtWitnessWith (stackStores model vm 320 alt 1000) p live sp vm pair m r
        script len cap main alt t := by
  obtain ⟨call, first, data⟩ := h
  obtain ⟨⟨pc, rs, heap⟩, answer, back, storage⟩ := runtime s .refl call
  have dest : pc = btcdRV64NewEngineBase + 1160 := back.1.trans call.2.1
  subst pc
  have pos : rs 2 = sp := back.2.1.trans call.2.2.1
  have g : rs 27 = r 27 := back.2.2.1.trans call.2.2.2.1
  have now := data.afterCall env.frame (kept_before back.2.2.2)
  have ready := env.after now.kept
  have image := ready.engine
  have engine := now.engine
  obtain ⟨⟨pc, regs, out⟩, trace, dest, top, thread, ptr, mem⟩ :=
    installAlt image.1 image.2.1 (engine.apart image.2.2.1) (engine.apart env.protectedFlag)
      env.flag ready.disabled env.read env.aligned engine.2.1 engine.2.2.1 now.vmSlot pos
  dsimp only at dest top thread ptr mem
  subst pc out
  have set := now.written (stackStores_framed heap vm 320 (rs 10) 1000 (by decide))
    (now.bytes.stack 320 (rs 10) 1000)
  exact ⟨rs 10, _, ⟨s, _, .refl, call, answer, back, rfl, storage, trace⟩,
    rfl, top, thread.trans g, ptr, first, storage, set⟩

/-- When the installed model has WITNESS off, the second response
installs a distinct alternate stack and reaches the tokenizer. -/
theorem AtAltWith.toTokenizer {model : Memory}
    (h : AtAltWith model p live sp vm pair m r script len cap main s)
    (env : Setup p live sp m)
    (witness : ∀ a, readLE (stackStores model vm 320 a 1000) vm 4 &&& 4096 = 0)
    (runtime : StackRuntime p (withObject (roots live vm pair) main (24 * 1003))
      respond s sp (r 27) (btcdRV64NewEngineBase + 1160) 1000) :
    ∃ alt t, ViaStack p (withObject (roots live vm pair) main (24 * 1003)) respond sp (r 27)
        (btcdRV64NewEngineBase + 1160) 1000 alt s t ∧
      AtTokenizerWith (stackStores model vm 320 alt 1000) p live sp vm pair m r
        script len cap main alt t := by
  obtain ⟨alt, ⟨pc, regs, heap⟩, via, dest, top, thread, ptr, first, storage, set⟩ :=
    h.toWitness env runtime
  dsimp only at dest top thread ptr set
  subst pc
  have loaded := (env.after set.kept).engine
  have flag : DataAccess p.readable vm 4 := by
    simpa using Spend.rvSlot (off := 0) (n := 4) set.engine.1.2.1 set.engine.2.2.1
      (by decide) (by decide) (by decide)
  have flags : readLE heap vm 4 = readLE (stackStores model vm 320 alt 1000) vm 4 := by
    simpa using set.bytes.read 0 4 (by decide)
  obtain ⟨t, run, addr, stack, tg, reg, same⟩ := skipWitness loaded.1 loaded.2.1 flag
    (by rw [flags]; exact witness _) ptr
  obtain ⟨u, v, initial, call, answer, back, result, alloc, trace⟩ := via
  exact ⟨alt, t, ⟨u, v, initial, call, answer, back, result, alloc, trace.trans run⟩,
    addr, stack.trans top, tg.trans thread, reg, first, storage,
    by rw [same]; exact set⟩

/-- With WITNESS off, the second response installs a distinct
alternate stack and reaches tokenizer initialization. -/
theorem AtAlt.toTokenizer (h : AtAlt p live sp vm pair m r script len cap main s)
    (env : Setup p live sp m) (witness : ((r 15).truncate 32).zeroExtend 64 &&& 4096 = 0)
    (runtime : StackRuntime p (withObject (roots live vm pair) main (24 * 1003))
      respond s sp (r 27) (btcdRV64NewEngineBase + 1160) 1000) :
    ∃ alt t, ViaStack p (withObject (roots live vm pair) main (24 * 1003)) respond sp (r 27)
        (btcdRV64NewEngineBase + 1160) 1000 alt s t ∧
      AtTokenizer p live sp vm pair m r script len cap main alt t :=
  AtAltWith.toTokenizer h env (fun a => by
    change readLE (stacksModel vm pair len r main a) vm 4 &&& 4096 = 0
    rw [stacksModel_flags]
    exact witness) runtime

end BtcLean.Impl.ISA.RV64.NewEngine
