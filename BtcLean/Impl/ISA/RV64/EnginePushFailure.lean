import BtcLean.Impl.ISA.RV64.EnginePushBox
import BtcLean.Impl.ISA.RV64.EnginePushPair
import BtcLean.Impl.ISA.RV64.PushOnlyFailed

/-!
  # The RV64 constructor's rejecting push-only scan

  The unlocking slice can stop at a
  truncated push. The scanner needs its own protected entry
  image and error helper layout at this stack depth.

  Checked claims:
  * The engine allocation preserves the protected runtime images
    and name fields needed by a failed token read.
  * A false scanner result either returns directly or reaches a
    failed live cursor and both typed error helpers before returning.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 16384

/-- The scanner's nested helper layout, the constructor's error
table and the live bytes retained across runtime responses. -/
structure PushErrorImage (p : Permissions) (live protect : Word → Prop)
    (m : Memory) (sp data : Word) (len : Nat) : Prop where
  /-- Both helpers are available at the scanner's call depth. -/
  support : PushOnly.ErrorSupport p protect m (pushStack sp) data len
  /-- The engine allocation preserves the string trampoline. -/
  toString : Span live btcdRV64ConcatString4TrampolineBase btcdRV64ConcatString4Trampoline.size ∧
    DisjointRead sp 296 btcdRV64ConcatString4TrampolineBase btcdRV64ConcatString4Trampoline.size
  /-- The constructor also jumps through the conversion trampoline. -/
  toBox : Loaded live sp m btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline
    (TextAccess p btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size)
  /-- The engine allocation preserves the string helper. -/
  concat : Span live btcdRV64ConcatString4Base btcdRV64ConcatString4.size ∧
    DisjointRead sp 296 btcdRV64ConcatString4Base btcdRV64ConcatString4.size
  /-- The engine allocation preserves the conversion helper. -/
  box : Span live btcdRV64ConvTBase btcdRV64ConvT.size ∧
    DisjointRead sp 296 btcdRV64ConvTBase btcdRV64ConvT.size
  /-- The constructor returns the linked error interface table. -/
  table : Loaded live sp m btcdRV64ErrorITabBase btcdRV64ErrorITab
    (Span p.readable btcdRV64ErrorITabBase btcdRV64ErrorITab.size)
  /-- The nested helpers retain the constructor's live bytes too. -/
  protects : ∀ a, live a → protect a

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory}
  {respond : State → Option State} {sp g data : Word} {sig : List UInt8} {s : State}

/-- The helper images and original name fields survive the first
allocation, the constructor stores and entry into the scanner. -/
theorem PushErrorImage.after (err : PushErrorImage p live protect m sp data sig.length)
    (image : ParserImage p live m sp g)
    (outside : OutsideTables sp 296 data sig.length
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (kept : Preserved live sp 296 m heap) :
    PushOnly.ErrorSupport p protect heap (pushStack sp) data sig.length := by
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
      toString := ⟨kept.mapped err.toString.1 err.toString.2 a.toString.1, a.toString.2⟩
      toBox := ⟨(err.toBox.after kept).1, a.toBox.2⟩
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
    active.pc = btcdRV64NextBase ∧ active.regs 10 = sp + 16 ∧
    ScriptView active.mem (sp + 16) data sig i ∧
    FailedAt active.mem data sig[i] i sig.length why ∧ CheckedTrace p active call ∧
    Next.ViaError p respond why call back ∧ CheckedTrace p back stop

/-- A false scanner result restores both links and retains the
protected bytes outside the call frame on either path. -/
theorem viaPush_of_false {r : Nat → Word}
    (h : PushOnly.Outcome p protect respond sp r m sig)
    (bad : Script.isPushOnly sig = false) :
    ∃ t, ViaPush p respond sp (r 10) sig ⟨btcdRV64PushOnlyBase, r, m⟩ t ∧
      t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧
      readLE t.mem (r 2) 8 = readLE m (r 2) 8 ∧ Scan.Keep protect sp m t.mem := by
  rcases h with direct | ⟨_, failure⟩
  · obtain ⟨_, t, path, _, ret, ⟨pc, _, top, tg, bit, _, frame, _⟩, link⟩ := direct
    rw [bad] at bit
    exact ⟨t, .inl (path.tail ret), pc, top, tg, bit, link, fun a n _ away => frame a n away⟩
  obtain ⟨i, hi, why, active, call, back, failed, path, addr, tok, view, atByte, trace, _,
    calls, _, t, run, _, ret, pc, _, top, tg, bit, link, kept, _⟩ := failure
  exact ⟨t, .inr ⟨i, hi, why, active, call, back, failed, path, addr, tok, view, atByte,
    trace, calls, run.tail ret⟩, pc, top, tg, bit, link, kept⟩

end BtcLean.Impl.ISA.RV64.NewEngine
