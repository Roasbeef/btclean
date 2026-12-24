import BtcLean.Impl.ISA.X86.VerifySavedPairMethodTemplateFields
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodP2SH
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodWitness

/-!
  # The checked verifier calls both P2PKH template helpers

  Load both relative targets from the original image. Frame writes
  in the verifier and helper callers leave the original script intact.

  Checked claims:
  * Both applicable template calls return false with their callers restored.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (payload)
open Eval.Checker
open Core.Legacy (image)

set_option maxRecDepth 65536

open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader signatureBuffer)
open VerifyWitness (sp low)
open Eval.InlineInsert

variable {hash signature key : List UInt8} {ptr address array : Word} {flags : Script.Flags}
  {origin target u z back done next : State} {ok : Bool}
  [supplied : Core.CallerMemory (BitVec 64)]

open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)

variable {t first earlier loop alloc : State} {items : Items} {heap : Memory}

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open Core.SequencePool renaming payload → poolPayload

variable {req start main : State} {code : Word} {yes empty : Bool}

/-- The two actual helper calls return false for the supplied
locking script and retain the verifier arguments. -/
theorem keyHashTemplates {m : Memory} (source : Source hash m true)
    (size : hash.length = 20) :
    TemplateReady permissions m coreAMD64VerifyScriptBase sp 0x6000 (registers 6) := by
  have small := (Spend.keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have p2sh : TemplateText permissions m sp (coreAMD64VerifyScriptBase + 0x265a0)
      coreAMD64IsPayToScriptHash :=
    ⟨source.loaded
      (Segment.mappedWith (i := imageIndex coreAMD64IsPayToScriptHashBase) (ordered small) rfl)
      (executable (by decide) (by decide +kernel)) (held (by decide +kernel)) (by decide),
      executable (by decide) (by decide +kernel),
      separate (by decide) (by decide +kernel) (by decide +kernel)⟩
  have program : TemplateText permissions m sp (coreAMD64VerifyScriptBase + 0x26c60)
      coreAMD64IsWitnessProgram :=
    ⟨source.loaded
      (Segment.mappedWith (i := imageIndex coreAMD64IsWitnessProgramBase) (ordered small) rfl)
      (executable (by decide) (by decide +kernel)) (held (by decide +kernel)) (by decide),
      executable (by decide) (by decide +kernel),
      separate (by decide) (by decide +kernel) (by decide +kernel)⟩
  have text := source.verdict size
  have rd : UserSpan permissions.readable sp 2632 := readable (by decide)
  have wr : UserSpan permissions.writable sp 2632 := writable (by decide) (by decide)
  refine ⟨text, rd, wr, by decide, ?_, ?_⟩
  · intro out rs f err frame args pk miss
    apply callP2SHWith (text.after frame) rd wr p2sh.2.1 _ args pk miss
    intro mem regs fl next top link script
    have image := (p2sh.after frame).after next
    have fields := keyHashFields (heap := mem) source size fun a k safe =>
      (next a k safe).trans (frame a k safe)
    refine keyHashP2SH image.1 (image.2.2.storeField 1840 24 (by decide))
      (Spend.xSlot rd (by decide)) (Spend.xSlot wr (by decide)) top link ?_ ?_ ?_
      (readable (by decide)) (separate (by decide) (by decide) (by decide)) image.2.1
    all_goals rw [script]
    exacts [readable (by decide), separate (by decide) (by decide) (by decide), fields.1]
  intro out rs f err frame args pk slot
  apply callWitnessWith (text.after frame) rd wr program.2.1 _ args pk slot
  intro mem regs fl next top link script
  have image := (program.after frame).after next
  have fields := keyHashFields (heap := mem) source size fun a k safe =>
    (next a k safe).trans (frame a k safe)
  refine keyHashWitness image.1 (image.2.2.storeField 1792 72 (by decide))
    (Spend.xSlot rd (by decide)) (Spend.xSlot wr (by decide)) top link ?_ ?_ ?_ ?_ ?_ ?_
    (readable (by decide)) (separate (by decide) (by decide) (by decide)) fields.2.2
    (readable (by decide)) (separate (by decide) (by decide) (by decide)) image.2.1
  all_goals rw [script]
  exacts [readable (by decide), separate (by decide) (by decide) (by decide), fields.1,
    readable (by decide), separate (by decide) (by decide) (by decide), fields.2.1]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
