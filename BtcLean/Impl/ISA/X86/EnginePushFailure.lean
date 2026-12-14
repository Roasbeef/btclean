import BtcLean.Impl.ISA.X86.EnginePushBox

/-!
  # The x86-64 constructor's rejecting push-only scan

  Unlike a parsed input, the unlocking slice can stop at a
  truncated push. The scanner needs its own protected entry
  image and error helper layout at this stack depth.

  Checked claims:
  * The engine allocation preserves the protected runtime images
    and name fields needed by a failed token read.
  * A false scanner result either returns directly or reaches a
    failed live cursor and both typed error helpers before returning.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 16384

/-- The scanner's nested helper layout, the constructor's error
table and the live bytes retained across runtime responses. -/
structure PushErrorImage (p : Permissions) (live protect : Word → Prop)
    (m : Memory) (sp : Word) : Prop where
  /-- Both helpers are available at the scanner's call depth. -/
  support : PushOnly.ErrorSupport p protect m (Scan.frame sp)
  /-- The engine allocation preserves the string helper. -/
  concat : Span live btcdAMD64ConcatString4Base btcdAMD64ConcatString4.size ∧
    DisjointRead sp 296 btcdAMD64ConcatString4Base btcdAMD64ConcatString4.size
  /-- The engine allocation preserves the conversion helper. -/
  box : Span live btcdAMD64ConvTBase btcdAMD64ConvT.size ∧
    DisjointRead sp 296 btcdAMD64ConvTBase btcdAMD64ConvT.size
  /-- The constructor returns the linked error interface table. -/
  table : Loaded live sp m btcdAMD64ErrorITabBase btcdAMD64ErrorITab
    (UserSpan p.readable btcdAMD64ErrorITabBase btcdAMD64ErrorITab.size)
  /-- The nested helpers retain the constructor's live bytes too. -/
  protects : ∀ a, live a → protect a

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory}
  {respond : State → Option State} {sp ra bp g fs data : Word} {sig : List UInt8} {s : State}

/-- The helper images and original name fields survive the first
allocation, the constructor stores and the pushed scanner link. -/
theorem PushErrorImage.after (err : PushErrorImage p live protect m sp)
    (image : ParserImage p live m sp g)
    (outside : OutsideTables sp 296 data sig.length
      btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (kept : Preserved live sp 296 m heap) :
    PushOnly.ErrorSupport p protect heap (Scan.frame sp) := by
  have a := err.support.layout
  have stable : Footprint.Preserves ⟨sp, 296, sp, sp⟩ live m heap :=
    fun addr n span away => kept addr n span away.1
  have safe := outside.2.2.1
  have names := stable.names a.names image.records
    ⟨safe, fun i hi => le_trans (by decide : 8 ≤ 296) (safe i hi),
      fun i hi => le_trans (by decide : 88 ≤ 296) (safe i hi)⟩
  exact { err.support with
    layout := { a with
      code := ⟨(image.next.after kept).1, a.code.2⟩
      concat := ⟨kept.mapped err.concat.1 err.concat.2 a.concat.1, a.concat.2⟩
      box := ⟨kept.mapped err.box.1 err.box.2 a.box.1, a.box.2⟩
      names := names } }

/-- A checked path through the scanner either uses no runtime
calls or reaches an actual failed token and both error helpers.
The returned state is the end of that same path. -/
def ViaPush (p : Permissions) (respond : State → Option State) (sp data : Word)
    (sig : List UInt8) (start stop : State) : Prop :=
  CheckedTrace p start stop ∨
  ∃ (i : Nat) (_hi : i < sig.length) (why : PushFailure) (active call back : State),
    Script.Token.read sig[i] (sig.drop (i + 1)) = none ∧ CheckedTrace p start active ∧
    active.pc = btcdAMD64NextBase ∧ active.regs 0 = sp + 8 ∧
    ScriptView active.mem (sp + 8) data sig i ∧
    FailedAt active.mem data sig[i] i sig.length why ∧ CheckedTrace p active call ∧
    Next.ViaError p respond why call back ∧ CheckedTrace p back stop

/-- A false scanner verdict gives a checked path to the restored
caller, preserving every protected read outside the two frames. -/
theorem viaPush_of_false
    (h : PushOnly.Outcome p protect respond sp ra bp g fs data sig m s false) :
    ∃ t, ViaPush p respond sp data sig s t ∧
      PushOnly.Returned sp ra bp g fs (Scan.Keep protect sp m) false t := by
  rcases h with direct | ⟨_, failure⟩
  · obtain ⟨before, t, run, _, ret, ⟨addr, top, rbp, thread, seg, no, frame⟩, lo, hi⟩ := direct
    exact ⟨t, .inl (run.tail ret), ⟨addr, top, rbp, thread, seg, no,
      fun a n _ away => frame a n away⟩, lo, hi⟩
  obtain ⟨i, hi, why, active, call, back, _, bad, path, _, pc, tok, view, failed, trace, _, _,
    calls, _, t, run, _, ret, done, _⟩ := failure
  exact ⟨t, .inr ⟨i, hi, why, active, call, back, bad, path, pc, tok, view, failed, trace,
    calls, run.tail ret⟩, done⟩

end BtcLean.Impl.ISA.X86.NewEngine
