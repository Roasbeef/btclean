import BtcLean.Impl.ISA.RV64.ExecuteFrame

/-!
  # The first tokenizer call on the returned RV64 engine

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

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old vm pair script len cap main alt ra : Word} {s : State} {pk : List UInt8}
  {respond : State → Option State}

/-- The wrapper, loop and Step symbols are executable and were live
throughout the constructor. -/
structure Images (p : Permissions) (live : Word → Prop) (old : Word) (m : Memory) : Prop where
  /-- The public method selects the ordinary execution loop. -/
  wrapper : Loaded live old m btcdRV64ExecuteBase btcdRV64Execute
    (TextAccess p btcdRV64ExecuteBase btcdRV64Execute.size)
  /-- The loop calls Step. -/
  loop : Loaded live old m btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop
    (TextAccess p btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop.size)
  /-- Step calls the tokenizer. -/
  method : Loaded live old m btcdRV64EngineStepBase btcdRV64EngineStep
    (TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)

/-- A live symbol outside the original frame is also outside the
common execution frame. -/
theorem reuse {addr : Word} {code : Array (BitVec 8)} {access : Prop}
    (free : StackClear live old) (h : Loaded live old m addr code access) :
    Loaded live (base old) m addr code access :=
  ⟨h.1, h.2.1, h.2.2.1, (separate (free _ _ h.2.2.1 h.2.2.2)).1⟩

/-- The two pointers in the constructor result came from allocations
outside the reserved constructor and parser stack. -/
theorem objectsClear
    (ret : Returned p live respond old vm pair main alt r m script len cap s)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48) :
    Clear old vm 440 ∧ Clear old pair 48 := by
  obtain ⟨_, ⟨u, _, path, _⟩, _⟩ := ret
  exact apart vm pair u path

/-- The data retained by a successful constructor is available before
the public execution method is called. -/
theorem returnedFrame (h : Success p live old vm pair m r script len cap main alt s) :
    FrameData p live old vm pair m r script len cap (completed m vm pair script len cap r main alt)
      s.mem := by
  obtain ⟨_, _, _, _, _, _, _, _, _, data⟩ := h
  exact data

/-- The first call's spills leave reads outside the common frame
unchanged. -/
theorem prefix_framed (heap : Memory) (sp vm ra : Word) :
    Framed heap (stepStores (saved heap sp vm ra) sp vm) sp 296 :=
  fun a n h => (stepStores_framed _ _ _ a n h).trans (saved_framed _ _ _ _ a n h)

/-- All original live reads outside the constructor's frame remain
available to the tokenizer after the first three execution prologues. -/
theorem prefix_kept (free : StackClear live old) (h : Preserved live old 296 m heap)
    (vm ra : Word) :
    Preserved live old 296 m (stepStores (saved heap (base old) vm ra) (base old) vm) :=
  fun a n alive outside =>
    (prefix_framed _ _ _ _ a n (separate (free _ _ alive outside)).1).trans (h a n alive outside)

/-- With the original stack and entry images the public Execute method
reaches Next on the engine returned by the constructor. -/
theorem firstNext (ret : Returned p live respond old vm pair main alt r m script len cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk)
    (stack : r 2 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48) (ra : Word) :
    CheckedArrives p (invoke s ra)
      (ToNext (saved s.mem (base old) vm ra) (base old) vm (r 27)) := by
  have engine := (separate (objectsClear ret apart).1).1
  obtain ⟨_, _, _, _, success⟩ := ret
  have data := returnedFrame success
  have layout := ctx.access.layout
  have write := region layout.write env.write
  have align := aligned layout.write layout.aligned
  have guard := (separate (free _ _ ctx.guard ctx.apart)).1
  have room : (readLE s.mem (r 27 + 16) 8).toNat < (child old).toNat := by
    rw [data.kept _ _ ctx.guard ctx.apart]
    exact ctx.room
  have bounds := enough layout.write env.write room
  obtain ⟨t, run, start⟩ := toStep success (reuse free images.wrapper) (reuse free images.loop)
    images.wrapper.2.2.2 images.loop.2.2.2 write align engine (stack.trans (caller old).symm)
    (caller_nonzero env stack) ctx.access.guard guard bounds.1 ra
  obtain ⟨u, tail, req⟩ := start.toNext success images.method (reuse free images.method).2.2.2
    write align engine ctx.access.guard guard bounds.2.1
  exact ⟨u, run.trans tail, req⟩

end BtcLean.Impl.ISA.RV64.Execute
