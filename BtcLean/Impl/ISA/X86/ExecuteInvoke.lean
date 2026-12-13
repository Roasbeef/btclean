import BtcLean.Impl.ISA.X86.ExecuteStep

/-!
  # The first tokenizer call on the returned x86-64 engine

  The caller chooses a fresh link and reuses the caller SP. The
  constructor's successful return and allocation evidence supply
  the engine, its script index and the separation needed to reuse
  the stack. The execution code must have been loaded and protected
  at the original entry.

  Checked claims:
  * No additional stack room or permissions are needed to reach Next.
  * The first Step supplies the returned engine's embedded tokenizer.
  * The prefix preserves the original protected memory outside the
    constructor frame.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old fs vm pair script len cap main alt ra : Word} {s : State} {f : Flags} {pk : List UInt8}
  {respond : State → Option State}

/-- The wrapper, loop and Step symbols are executable and were live
throughout the constructor. -/
structure Images (p : Permissions) (live : Word → Prop) (old : Word) (m : Memory) : Prop where
  /-- The public method selects the ordinary execution loop. -/
  wrapper : Loaded live old m btcdAMD64ExecuteBase btcdAMD64Execute
    (UserSpan p.executable btcdAMD64ExecuteBase btcdAMD64Execute.size)
  /-- The loop calls Step. -/
  loop : Loaded live old m btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop
    (UserSpan p.executable btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop.size)
  /-- Step calls the tokenizer. -/
  method : Loaded live old m btcdAMD64EngineStepBase btcdAMD64EngineStep
    (UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)

/-- The two pointers in the constructor result came from allocations
outside the reserved constructor and parser stack. -/
theorem objectsClear
    (ret : Returned p live respond old fs vm pair main alt r f m script len cap s)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48) :
    Clear old vm 440 ∧ Clear old pair 48 := by
  obtain ⟨_, ⟨u, _, path, _⟩, _⟩ := ret
  exact apart vm pair u path

/-- The data retained by a successful constructor is available before
the public execution method is called. -/
theorem returnedFrame (h : Success p live old fs vm pair m r script len cap main alt s) :
    FrameData p live old vm pair m r script len cap (completed m vm pair script len cap r main alt)
      s.mem := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, data⟩ := h
  exact data

/-- The initial link and three execution prologues leave all reads
outside the common frame unchanged. -/
theorem prefix_framed (heap : Memory) (sp vm bp ra : Word) :
    Framed heap (stepStores (saved (incoming heap sp ra) sp vm bp) sp vm) sp 440 :=
  fun a n h => (stepStores_framed _ _ _ a n h).trans (beforeStep_framed _ _ _ _ _ a n h)

/-- The protected reads outside the constructor's stack remain
available at the first tokenizer call. -/
theorem prefix_kept (free : StackClear live old) (h : Preserved live old 296 m heap)
    (vm bp ra : Word) :
    Preserved live old 296 m (stepStores
      (saved (incoming heap (child old) ra) (child old) vm bp) (child old) vm) :=
  fun a n alive outside =>
    (prefix_framed _ _ _ _ _ a n (separate (free _ _ alive outside))).trans (h a n alive outside)

/-- With the original stack and entry images the public Execute method
reaches Next on the engine returned by the constructor. -/
theorem firstNext (ret : Returned p live respond old fs vm pair main alt r f m script len cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48) (ra : Word) :
    CheckedArrives p (invoke s ra)
      (ToNext (saved (incoming s.mem (child old) ra) (child old) vm (r 5))
        (child old) fs vm (r 14)) := by
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  obtain ⟨initial, t, run, start⟩ := toStep success env ctx images.wrapper images.loop
    free clear stack ra
  obtain ⟨_, u, tail, req⟩ := start.toNext success env ctx images.method free clear
  exact ⟨initial, u, run.trans tail, req⟩

end BtcLean.Impl.ISA.X86.Execute
