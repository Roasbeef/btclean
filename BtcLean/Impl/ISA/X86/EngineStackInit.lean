import BtcLean.Impl.ISA.X86.EngineBytes

/-!
  # Both x86-64 stack allocations from the parsed script array

  Each step takes the current model of the engine bytes. This
  carries the P2SH marker through the same checked stack calls.
  The first stack must be live during allocation of the second.
  In each case the constructor chooses the capacity and installs
  the pointer it receives from the allocator.

  Checked claims:
  * The script assignment reaches the first stack request.
  * The first allocation installs the main stack and reaches the
    alternate stack request.
  * The second response installs the alternate stack and reaches
    the WITNESS test with the engine pointer in RBX.
  * With WITNESS off the second allocation installs the alternate
    stack and reaches the tokenizer setup.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (assigned assigned_framed stackStores stackStores_framed
  roots withObject kept_before)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {respond : State → Option State} {sp fs vm pair script len cap main alt : Word} {s : State}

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
    readLE (stacksModel vm pair len r main alt) vm 4 = ((r 8).truncate 32).zeroExtend 64 := by
  have flags : readLE (fields (fun _ => 0) vm r) (vm + 0) 4 =
      ((r 8).truncate 32).zeroExtend 64 := by
    rw [← Next.readFour, fields_flags]
  suffices h : readLE (stacksModel vm pair len r main alt) (vm + 0) 4 =
      readLE (fields (fun _ => 0) vm r) (vm + 0) 4 by
    simpa using h.trans flags
  unfold stacksModel mainModel stackStores scriptsModel assigned
  split <;> simp (disch := decide) only [DisjointRead.read_field]

/-- The first stack request retains the given model of the assigned engine. -/
def AtMainWith (model : Memory) (p : Permissions) (live : Word → Prop) (sp fs vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap : Word) (s : State) : Prop :=
  StackCall p sp (r 14) fs (btcdAMD64NewEngineBase + 1447) 1003 s ∧
  FrameData p live sp vm pair m r script len cap model s.mem

/-- The first stack request has the assigned scripts, the original
caller slots and the chosen script index. -/
def AtMain (p : Permissions) (live : Word → Prop) (sp fs vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap : Word) (s : State) : Prop :=
  AtMainWith (scriptsModel vm pair len r)
    p live sp fs vm pair m r script len cap s

/-- Given the checked assignment from a parsed pair, the main
stack request retains the assigned model when MINIMALDATA is off. -/
theorem FrameData.toMain {model : Memory}
    (frame : FrameData p live sp vm pair m r script len cap model s.mem)
    (env : Setup p live sp m) (support : StackSetup p live sp m)
    (bp : s.regs 5 = sp + 192) (thread : s.regs 14 = r 14)
    (lo : s.regs 46 = 0) (hi : s.regs 47 = 0)
    (minimal : (readLE (assigned s.mem vm pair len) vm 4).getLsbD 8 = false)
    (written : CheckedArrives p s (fun t =>
      t.pc = btcdAMD64NewEngineBase + 1404 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = s.regs 5 ∧
      t.regs 14 = s.regs 14 ∧ t.fsBase = fs ∧ t.regs 46 = s.regs 46 ∧ t.regs 47 = s.regs 47 ∧
      t.regs 7 = vm ∧ t.mem = assigned s.mem vm pair len)) :
    CheckedArrives p s (AtMainWith (assigned model vm pair len) p live sp fs vm pair m r
      script len cap) := by
  obtain ⟨user, ⟨pc, regs, flags, out, tls⟩, trace, dest, top, base, g, segment, low, high,
    ptr, mem⟩ := written
  dsimp only at dest top base g segment low high ptr mem
  subst pc tls out
  have data := frame.written (assigned_framed s.mem vm pair len) (frame.bytes.assign pair len)
  have loaded := (env.after data.kept).engine
  have read : UserSpan p.readable vm 440 := frame.engine.1.2.1
  have flag : UserSpan p.readable vm 4 := by simpa using read.field 0 4 (by decide)
  obtain ⟨_, t, run, call, same⟩ := requestMain (f := flags) (fs := fs)
    (support.after data.kept) loaded.1 loaded.2.1
    (by simpa using env.read.field 0 8 (by decide)) (by simpa using env.write.field 0 8 (by decide))
    top (base.trans bp) (g.trans thread) (low.trans lo) (high.trans hi) flag ptr minimal
  exact ⟨user, t, trace.trans run, call, by rw [same]; exact data.push _⟩

/-- After script assignment the constructor requests its main stack
when MINIMALDATA is off. -/
theorem Parsed.toMain (h : Parsed p live sp fs vm pair m r script len cap s)
    (env : Setup p live sp m) (support : StackSetup p live sp m)
    (minimal : (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false) :
    CheckedArrives p s (AtMain p live sp fs vm pair m r script len cap) := by
  obtain ⟨pc, rs, f, heap, tls⟩ := s
  have addr : pc = btcdAMD64NewEngineBase + 1316 := h.pc
  have seg : tls = fs := h.segment
  subst pc tls
  have ready := env.after h.kept
  have image := ready.engine
  have engine := h.engine
  refine h.frameData.toMain (s := ⟨_, rs, f, heap, fs⟩) env support h.frame h.thread h.low h.high
    ?_ (assign (f := f) (fs := fs) image.1 image.2.1 (engine.apart image.2.2.1)
      (engine.apart env.protectedFlag) env.flag ready.disabled env.read engine.1.2.1
      engine.2.1 h.vmSlot h.initialized h.top h.sigLen h.base)
  rw [(assigned_fields h.initialized pair len).2.2]
  exact minimal

private theorem resumeStack {link g : Word} {n : Nat} {t : State}
    (call : StackCall p sp g fs link n s) (back : Next.Resumes live s t) :
    t.pc = link ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = sp + 192 ∧ t.regs 14 = g ∧
    t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ Tokenizer.Keeps live s.mem t.mem := by
  obtain ⟨_, rsp, bp, thread, seg, lo, hi, _, slot, _⟩ := call
  obtain ⟨addr, stack, base, goroutine, tls, low, high, keep⟩ := back
  rw [rsp] at addr stack
  exact ⟨addr.trans slot, stack, base.trans bp, goroutine.trans thread, tls.trans seg,
    low.trans lo, high.trans hi, keep⟩

/-- The second stack request retains the engine model and the first allocation. -/
def AtAltWith (model : Memory) (p : Permissions) (live : Word → Prop) (sp fs vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap main : Word) (s : State) : Prop :=
  StackCall p sp (r 14) fs (btcdAMD64NewEngineBase + 1531) 1000 s ∧
  Allocated p (roots live vm pair) sp main (24 * 1003) ∧
  FrameData p live sp vm pair m r script len cap model s.mem

/-- The second stack request points at an engine with the first
stack installed. -/
def AtAlt (p : Permissions) (live : Word → Prop) (sp fs vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap main : Word) (s : State) : Prop :=
  AtAltWith (mainModel vm pair len r main)
    p live sp fs vm pair m r script len cap main s

/-- The main stack response installs the pointer in the current
engine model and reaches the alternate stack request. -/
theorem AtMainWith.toAlt {model : Memory}
    (h : AtMainWith model p live sp fs vm pair m r script len cap s)
    (env : Setup p live sp m) (support : StackSetup p live sp m)
    (runtime : StackRuntime p (roots live vm pair) respond s sp (r 14) fs
      (btcdAMD64NewEngineBase + 1447) 1003) :
    ∃ main t, ViaStack p (roots live vm pair) respond sp (r 14) fs
        (btcdAMD64NewEngineBase + 1447) 1003 main s t ∧
      AtAltWith (stackStores model vm 288 main 1003) p live sp fs vm pair m r
        script len cap main t := by
  obtain ⟨call, data⟩ := h
  obtain ⟨⟨pc, rs, f, heap, tls⟩, answer, back, storage⟩ := runtime s .refl call
  obtain ⟨dest, pos, base, g, seg, low, high, keep⟩ := resumeStack call back
  dsimp only at dest pos base g seg low high keep
  subst pc tls
  have now := data.afterCall env.frame keep
  have ready := env.after now.kept
  have image := ready.engine
  have engine := now.engine
  obtain ⟨_, ⟨pc, regs, flags, out, tls⟩, trace, dest, top, bp, thread, segment, lo, hi, _, mem⟩ :=
    installMain (f := f) (fs := fs) image.1 image.2.1 (engine.apart image.2.2.1)
      (engine.apart env.protectedFlag) env.flag ready.disabled env.read engine.2.1 now.vmSlot pos
  dsimp only at dest top bp thread segment lo hi mem
  subst pc tls out
  have set := now.written (stackStores_framed heap vm 288 (rs 0) 1003 (by decide))
    (now.bytes.stack 288 (rs 0) 1003)
  have loaded := (env.after set.kept).engine
  obtain ⟨_, t, run, req, same⟩ := requestAlt (f := flags) (fs := fs)
    (support.after set.kept) loaded.1 loaded.2.1
    (by simpa using env.read.field 0 8 (by decide)) (by simpa using env.write.field 0 8 (by decide))
    top (bp.trans base) (thread.trans g) (lo.trans low) (hi.trans high)
  exact ⟨rs 0, t, ⟨s, _, .refl, call, answer, back, rfl, storage, trace.trans run⟩,
    req, storage, by rw [same]; exact set.push _⟩

/-- Returning from the main stack allocation installs its pointer
and requests a separate alternate stack. -/
theorem AtMain.toAlt (h : AtMain p live sp fs vm pair m r script len cap s)
    (env : Setup p live sp m) (support : StackSetup p live sp m)
    (runtime : StackRuntime p (roots live vm pair) respond s sp (r 14) fs
      (btcdAMD64NewEngineBase + 1447) 1003) :
    ∃ main t, ViaStack p (roots live vm pair) respond sp (r 14) fs
        (btcdAMD64NewEngineBase + 1447) 1003 main s t ∧
      AtAlt p live sp fs vm pair m r script len cap main t :=
  AtMainWith.toAlt h env support runtime

/-- Both stack allocations and the supplied model survive to the
WITNESS test and the branch to tokenizer setup. -/
def StacksAt (offset : Word) (model : Memory) (p : Permissions) (live : Word → Prop)
    (sp fs vm pair : Word) (m : Memory) (r : Nat → Word) (script len cap main alt : Word)
    (s : State) : Prop :=
  s.pc = btcdAMD64NewEngineBase + offset ∧ s.regs 4 = sp + 8 ∧ s.regs 5 = sp + 192 ∧
  s.regs 14 = r 14 ∧ s.fsBase = fs ∧ s.regs 46 = 0 ∧ s.regs 47 = 0 ∧
  s.regs 3 = vm ∧ Allocated p (roots live vm pair) sp main (24 * 1003) ∧
  Allocated p (withObject (roots live vm pair) main (24 * 1003)) sp alt (24 * 1000) ∧
  FrameData p live sp vm pair m r script len cap model s.mem

/-- Both stack allocations and the supplied model are live at tokenizer entry. -/
def AtTokenizerWith (model : Memory) (p : Permissions) (live : Word → Prop) (sp fs vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap main alt : Word) (s : State) : Prop :=
  StacksAt 1724 model p live sp fs vm pair m r script len cap main alt s

/-- With the script slice and both stack headers installed, the
constructor is ready to initialize its tokenizer. -/
def AtTokenizer (p : Permissions) (live : Word → Prop) (sp fs vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap main alt : Word) (s : State) : Prop :=
  AtTokenizerWith (stacksModel vm pair len r main alt)
    p live sp fs vm pair m r script len cap main alt s

/-- Returning from the second allocation installs the alternate
stack and reaches the WITNESS test for either flag value. -/
theorem AtAltWith.toWitness {model : Memory}
    (h : AtAltWith model p live sp fs vm pair m r script len cap main s)
    (env : Setup p live sp m)
    (runtime : StackRuntime p (withObject (roots live vm pair) main (24 * 1003))
      respond s sp (r 14) fs (btcdAMD64NewEngineBase + 1531) 1000) :
    ∃ alt t, ViaStack p (withObject (roots live vm pair) main (24 * 1003)) respond sp (r 14) fs
        (btcdAMD64NewEngineBase + 1531) 1000 alt s t ∧
      StacksAt 1596 (stackStores model vm 320 alt 1000) p live sp fs vm pair m r
        script len cap main alt t := by
  obtain ⟨call, first, data⟩ := h
  obtain ⟨⟨pc, rs, f, heap, tls⟩, answer, back, storage⟩ := runtime s .refl call
  obtain ⟨dest, pos, base, g, seg, low, high, keep⟩ := resumeStack call back
  dsimp only at dest pos base g seg low high keep
  subst pc tls
  have now := data.afterCall env.frame (kept_before keep)
  have ready := env.after now.kept
  have image := ready.engine
  have engine := now.engine
  obtain ⟨_, ⟨pc, regs, flags, out, tls⟩, trace, dest, top, bp, thread, segment, lo, hi,
    ptr, mem⟩ :=
    installAlt (f := f) (fs := fs) image.1 image.2.1 (engine.apart image.2.2.1)
      (engine.apart env.protectedFlag) env.flag ready.disabled env.read engine.2.1 now.vmSlot pos
  dsimp only at dest top bp thread segment lo hi ptr mem
  subst pc tls out
  have set := now.written (stackStores_framed heap vm 320 (rs 0) 1000 (by decide))
    (now.bytes.stack 320 (rs 0) 1000)
  exact ⟨rs 0, _, ⟨s, _, .refl, call, answer, back, rfl, storage, trace⟩,
    rfl, top, bp.trans base, thread.trans g, rfl, lo.trans low, hi.trans high,
    ptr, first, storage, set⟩

/-- A checked continuation after a stack response adds no external call. -/
theorem ViaStack.append {start t : State} {g link : Word} {n : Nat}
    (path : ViaStack p live respond sp g fs link n alt start s)
    (run : CheckedTrace p s t) :
    ViaStack p live respond sp g fs link n alt start t := by
  obtain ⟨u, v, trace, call, answer, back, eq, alloc, tail⟩ := path
  exact ⟨u, v, trace, call, answer, back, eq, alloc, tail.trans run⟩

/-- When the installed model has WITNESS off, the second response
installs a distinct alternate stack and reaches the tokenizer. -/
theorem AtAltWith.toTokenizer {model : Memory}
    (h : AtAltWith model p live sp fs vm pair m r script len cap main s)
    (env : Setup p live sp m)
    (witness : ∀ a, (readLE (stackStores model vm 320 a 1000) vm 4).getLsbD 12 = false)
    (runtime : StackRuntime p (withObject (roots live vm pair) main (24 * 1003))
      respond s sp (r 14) fs (btcdAMD64NewEngineBase + 1531) 1000) :
    ∃ alt t, ViaStack p (withObject (roots live vm pair) main (24 * 1003)) respond sp (r 14) fs
        (btcdAMD64NewEngineBase + 1531) 1000 alt s t ∧
      AtTokenizerWith (stackStores model vm 320 alt 1000) p live sp fs vm pair m r
        script len cap main alt t := by
  obtain ⟨alt, ⟨pc, regs, flags, heap, tls⟩, path, addr, top, bp, thread, seg, lo, hi,
    ptr, first, storage, set⟩ := h.toWitness env runtime
  dsimp only at addr top bp thread seg lo hi ptr set
  subst pc tls
  have loaded := (env.after set.kept).engine
  have read : UserSpan p.readable vm 440 := set.engine.1.2.1
  have flag : UserSpan p.readable vm 4 := by simpa using read.field 0 4 (by decide)
  have flagEq : readLE heap vm 4 = readLE (stackStores model vm 320 alt 1000) vm 4 := by
    simpa using set.bytes.read 0 4 (by decide)
  obtain ⟨_, t, run, addr, stack, rbp, tg, segment, l, u, reg, same⟩ :=
    skipWitness (f := flags) (fs := fs) loaded.1 loaded.2.1 flag
      (by rw [flagEq]; exact witness _) ptr
  exact ⟨alt, t, ViaStack.append path run,
    addr, stack.trans top, rbp.trans bp, tg.trans thread, segment,
    l.trans lo, u.trans hi, reg, first, storage, by rw [same]; exact set⟩

/-- With WITNESS off, the second response installs a distinct
alternate stack and reaches tokenizer initialization. -/
theorem AtAlt.toTokenizer (h : AtAlt p live sp fs vm pair m r script len cap main s)
    (env : Setup p live sp m) (witness : (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = false)
    (runtime : StackRuntime p (withObject (roots live vm pair) main (24 * 1003))
      respond s sp (r 14) fs (btcdAMD64NewEngineBase + 1531) 1000) :
    ∃ alt t, ViaStack p (withObject (roots live vm pair) main (24 * 1003)) respond sp (r 14) fs
        (btcdAMD64NewEngineBase + 1531) 1000 alt s t ∧
      AtTokenizer p live sp fs vm pair m r script len cap main alt t :=
  AtAltWith.toTokenizer h env (fun a => by
    change (readLE (stacksModel vm pair len r main a) vm 4).getLsbD 12 = false
    rw [stacksModel_flags]
    exact witness) runtime

end BtcLean.Impl.ISA.X86.NewEngine
