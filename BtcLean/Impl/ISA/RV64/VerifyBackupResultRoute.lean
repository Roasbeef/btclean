import BtcLean.Impl.ISA.RV64.VerifyBackupResultTemplates

/-!
  # Following the P2SH and witness checks on RV64

  Checked claims:
  * The verifier still has the helper code, guard and witness vector.
  * A nonempty unexpected witness overrides a successful signature check.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open KeyHash (HandlerHistory Compared PairRemoved AfterPair Decided AtCompare)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} {method : UInt8} {a b q first site : State}

open BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (signatureBuffer)
variable {x y p final : State} {ok empty : Bool}

open Core.SequencePool (headers payload reader)
open KeyHash (trueStack falseStack AtResult ImageAt OperandsReleased TrueDepth)
open BtcLean.Impl.ISA.SpendImages
open VerifySequenceFixture (readable)

open Core.StackItems (withRegion withItems Owned restrictFresh)
open VerifySequenceFixture (live imageIndex kept releases)
open VerifySequencePool (respond)
open KeyHash (trueStack_header falseStack_header)

variable [supplied : Core.CallerMemory (BitVec 64)]

open KeyHash (staticByte staticSpan)
open VerifySequenceFixture (ordered writable executable)
open BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (Segment)

/-- The locking return supplies the linked P2SH and witness programs,
the guard and the witness view for the original caller. -/
theorem ResultExit.templates
    (h : ResultExit flags hash left right ptr address s v out empty true)
    (size : hash.length = 20) :
    TemplateEnv permissions out.mem coreRV64VerifyScriptBase sp (templateLow sp)
      0x6028 0x4900 (registers flags) flags.witness empty := by
  have image := h.image
  have mapped : Text.Mapped coreRV64VerifyScriptBase coreRV64VerifyScript out.mem :=
    image.mapped size (imageIndex coreRV64VerifyScriptBase) rfl (by decide +kernel)
  have ex := executable .verify (by decide +kernel)
  have code := region_mapped mapped 0 1116
  have body := region_span ex.2 (show 0 + 1116 ≤ coreRV64VerifyScript.size by decide +kernel)
  rw [BitVec.add_zero] at code body
  have loc : registers flags 11 = 0x3000 := rfl
  refine ⟨⟨code, ⟨ex.1, body⟩, away (by decide +kernel)⟩,
    ⟨image.mapped size (imageIndex coreRV64IsPayToScriptHashBase) rfl (by decide +kernel),
      executable .hash (by decide +kernel), away (by decide +kernel)⟩,
    ⟨image.mapped size (imageIndex coreRV64IsWitnessProgramBase) rfl (by decide +kernel),
      executable .witness (by decide +kernel), away (by decide +kernel)⟩,
    by decide, by decide,
    ⟨readable (by decide), writable (by decide) (by decide)⟩,
    ⟨readable (by decide), writable (by decide) (by decide)⟩,
    ⟨⟨by decide, readable (by decide)⟩, away (by decide), h.caller.cell⟩,
    ⟨⟨by decide, readable (by decide)⟩, away (by decide)⟩, ?_,
    fun _ => ⟨away (by decide), h.view⟩⟩
  rw [loc]
  exact ⟨⟨by decide, readable (by decide)⟩, away (by decide), resultTemplates image size⟩

/-- The template tests keep a true signature exactly when the enabled
witness check sees no unexpected input witness. -/
theorem ResultExit.route (h : ResultExit flags hash left right ptr address s v out empty true)
    (size : hash.length = 20) (source : s.regs 18 = 0x4900)
    (valid : flags.witness = true → flags.p2sh = true) :
    CheckedArrives permissions out (fun t =>
      Routed sp (templateLow sp) out.mem t.mem ∧
        Decision coreRV64VerifyScriptBase sp 0x6028 (registers flags) t.mem
          (!(flags.witness && !empty)) t) := by
  obtain ⟨a, trace, choice⟩ := h.testTrue size
  have same := choice.2.1
  have env := h.templates size
  have bit := h.caller.bit
  rw [← same] at env bit
  have safe : ClearSafe coreRV64VerifyScriptBase sp 0x4900 (registers flags) flags.witness := by
    rw [ClearSafe, show registers flags 11 = 0x3000 from rfl]
    exact ⟨away (by decide +kernel), away (by decide), away (by decide), fun _ => away (by decide)⟩
  obtain ⟨witness, selector, clean⟩ := resultMasks flags
  obtain ⟨_, _, _, _, _, _, saved, _⟩ := h.restore
  obtain ⟨t, path, frame, decision⟩ :=
    routeShort env safe choice (saved.trans source) witness (bit.trans selector) valid clean
  exact ⟨t, trace.trans path, frame, decision⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
