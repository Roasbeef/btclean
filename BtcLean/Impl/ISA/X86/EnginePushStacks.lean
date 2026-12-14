import BtcLean.Impl.ISA.X86.EnginePushModel

/-!
  # Stack allocation for the marked x86-64 engine

  The constructor still tests MINIMALDATA and WITNESS after the
  P2SH check. Both tests read the original flags because setting
  the marker changes neither the flags nor the script index.

  Checked claims:
  * A parsed, marked script pair reaches the main stack request
    with the appropriate initial script index.
  * The two successful stack requests give distinct allocations
    and the ordinary stack model with the P2SH marker set.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (assigned stackStores)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {respond : State → Option State} {sp fs vm pair script len cap : Word} {s : State} {f : Flags}

private theorem readFlags (heap : Memory) (vm : Word) :
    readLE (mark heap vm) vm 4 = readLE heap vm 4 := by
  suffices h : readLE (mark heap vm) (vm + 0) 4 = readLE heap (vm + 0) 4 by simpa using h
  simp (disch := decide) only [mark, DisjointRead.read_field]

/-- The parsed pair in a marked engine reaches the main stack request
with its marker intact and the selected script index installed. -/
theorem ParsedWith.toMarkedMain
    (h : ParsedWith (fun heap => Marked heap vm r) p live sp fs vm pair m r script len cap s)
    (env : Setup p live sp m) (support : StackSetup p live sp m)
    (minimal : (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false) :
    CheckedArrives p s (AtMainWith (mark (scriptsModel vm pair len r) vm)
      p live sp fs vm pair m r script len cap) := by
  obtain ⟨pc, rs, flags, heap, tls⟩ := s
  obtain ⟨addr, top, bp, thread, seg, lo, hi, size, _, base, engine, array, init, first, second,
    pairSlot, vmSlot, saved, kept⟩ := h
  dsimp only at addr top bp thread seg lo hi size base init first second pairSlot vmSlot saved kept
  subst pc tls
  have ready := env.after kept
  have image := ready.engine
  have frame : FrameData p live sp vm pair m r script len cap
      (mark (fields (fun _ => 0) vm r) vm) heap :=
    ⟨engine, array, init.bytes, first, second, pairSlot, vmSlot, saved, kept⟩
  have index : readLE heap (vm + 152) 8 = 0 := by
    rw [frame.bytes.read 152 8 (by decide)]
    simp (disch := decide) only [mark, fields, DisjointRead.read_field]
    simp [readLE]
  have flag : readLE (assigned heap vm pair len) (vm + 0) 4 =
      ((r 8).truncate 32).zeroExtend 64 := by
    rw [(frame.bytes.assign pair len).read 0 4 (by decide)]
    unfold assigned
    split <;> simp (disch := decide) only [mark, DisjointRead.read_field]
    all_goals rw [← Next.readFour, fields_flags]
  unfold scriptsModel
  rw [← assigned_mark]
  refine frame.toMain (s := ⟨_, rs, flags, heap, fs⟩) env support bp thread lo hi ?_
    (assignAtZero (f := flags) (fs := fs) image.1 image.2.1 (engine.apart image.2.2.1)
      (engine.apart env.protectedFlag) env.flag ready.disabled env.read engine.1.2.1 engine.2.1
      vmSlot index top size base)
  have eq : readLE (assigned heap vm pair len) vm 4 = ((r 8).truncate 32).zeroExtend 64 := by
    simpa using flag
  rw [eq]
  exact minimal

/-- With MINIMALDATA and WITNESS disabled, the two successful stack
allocations retain both parsed headers and the marked engine and
reach tokenizer initialization. -/
theorem ParsedWith.markedStacks
    (h : ParsedWith (fun heap => Marked heap vm r) p live sp fs vm pair m r script len cap s)
    (path : ViaPair p live respond sp fs vm pair r f m s)
    (env : Setup p live sp m) (support : StackSetup p live sp m)
    (allocations : StackAllocations p live respond sp fs r f m)
    (minimal : (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false)
    (witness : (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = false) :
    ∃ main alt t, ViaStacks p live respond sp fs vm pair main alt r f m t ∧
      AtTokenizerWith (mark (stacksModel vm pair len r main alt) vm)
        p live sp fs vm pair m r script len cap main alt t := by
  obtain ⟨_, u, trace, atMain⟩ := h.toMarkedMain env support minimal
  have objects := path.append trace
  obtain ⟨mainCall, next⟩ := allocations vm pair u objects
  obtain ⟨main, v, firstStack, atAlt⟩ := atMain.toAlt env support mainCall
  have disabled (a : Word) :
      (readLE (stackStores (stackStores (mark (scriptsModel vm pair len r) vm)
        vm 288 main 1003) vm 320 a 1000) vm 4).getLsbD 12 = false := by
    rw [stacks_mark, readFlags, stacksModel_flags]
    exact witness
  obtain ⟨alt, t, secondStack, start⟩ := atAlt.toTokenizer env disabled (next main v firstStack)
  rw [stacks_mark] at start
  exact ⟨main, alt, t, ⟨u, v, objects, firstStack, secondStack⟩, start⟩

end BtcLean.Impl.ISA.X86.NewEngine
