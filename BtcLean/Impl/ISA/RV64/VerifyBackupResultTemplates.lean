import BtcLean.Impl.ISA.RV64.VerifyBackupResultTest
import BtcLean.Impl.ISA.RV64.VerifyKeyHashTrueReturn

/-!
  # The original P2PKH image and template checks on RV64

  Checked claims:
  * The reached script object still supplies the complete script bytes.
  * Both template predicates fail and the verifier reads the correct flags.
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

/-- The actual locking script has 25 bytes and starts with OP_DUP.
It matches neither P2SH nor a witness program. -/
theorem resultTemplates (h : ImageAt hash m) (size : hash.length = 20) :
    Nonmatching permissions m 0x3000 (Slots (templateLow sp) sp (fun _ _ => True)) := by
  let pk : List UInt8 := 118 :: 169 :: 20 :: (hash ++ [136, 172])
  have length : pk.length = 25 := by simp [pk, size]
  have small : pk.length ≤ 10000 := by omega
  have lay := ordered small
  have storage : Core.Storage m 0x3000 0x10000 pk.length := by
    refine .inr ⟨?_, ?_⟩
    · rw [Tokenizer.Keeps.read h (staticSpan (by decide))]
      exact Core.SequenceScript.readSizeWith (i := 3) lay rfl (by omega)
    rw [Tokenizer.Keeps.read h (staticSpan (by decide))]
    exact Segment.readFieldWith (i := 1) lay rfl
  have view := Core.SequenceScript.scriptWith (fallback := supplied.bytes) (base := 0x10000)
    (i := imageIndex 0x10000) lay rfl small (by decide)
  have span : Span staticByte 0x10000 pk.length := staticSpan (by rw [length]; decide)
  refine .inr ⟨0x10000, _, pk, storage, view.after (fun i hi => h _ (span.2 i hi)),
    ⟨by decide, readable (by decide)⟩, readable (by rw [length]; decide),
    ⟨away (by decide), away (by decide), trivial⟩,
    ⟨away (by rw [length]; decide), away (by rw [length]; decide), trivial⟩, ?_, ?_⟩
  · simp [Script.isPayToScriptHash, length]
  simp [Script.witnessProgram?, pk, size]

omit supplied in
/-- The verifier masks select the original P2SH and witness flags.
The policy-only clean-stack bit is clear. -/
theorem resultMasks (flags : Flags) :
    registers flags 13 &&& 2048 = (if flags.witness then 2048 else 0) ∧
    registers flags 13 &&& 1 = (if flags.p2sh then 1 else 0) ∧
    registers flags 13 &&& 256 = 0 := by
  cases flags
  decide +revert +kernel

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
