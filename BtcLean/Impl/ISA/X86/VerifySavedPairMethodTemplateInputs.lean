import BtcLean.Impl.ISA.X86.VerifySavedPairMethodTrueRoute
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodTemplates

/-!
  # The saved flags and witness header

  Recover both actual witness cursors from the original caller.
  The verifier checks them only on the enabled true branch.

  Checked claims:
  * The witness and P2SH tests use the original consensus flag bits.
  * The template checks select the actual public Boolean and status.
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

open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)

variable {t first earlier loop alloc : State} {items : Items} {heap : Memory}

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open Core.SequencePool renaming payload → poolPayload

variable {req start main : State} {code : Word} {yes empty : Bool}

variable {m : Memory}

/-- The policy bit for a clean stack is not a consensus flag. -/
theorem cleanClear (flags : Script.Flags) : Spend.coreFlagWord flags &&& 256 = 0 := by
  have clear := (Spend.coreFlagWord_masks flags).2.2.2.2.2.2.2
  have mask : (~~~(0x20e15 : BitVec 32) &&& 256) = 256 := by decide
  calc
    _ = Spend.coreFlagWord flags &&& (~~~(0x20e15 : BitVec 32) &&& 256) := by rw [mask]
    _ = 0 := by rw [← BitVec.and_assoc, clear]; decide

/-- After the locking return all three flag tests, both script
and witness pointers and the witness emptiness test agree with the caller. -/
theorem verifiedInputs (m : Memory) (empty : Bool) (size : hash.length = 20) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    VerifiedEval flags hash signature key ptr address array origin target u z done t ok →
      TemplateInputs permissions t.mem sp (registers 6) Core.SequenceWitness.address
        array (array + 24) flags.p2sh flags.witness empty := by
  intro supplied h
  have input := h.caller.caller.2.2.2.1
  have flagsWord : (readLE t.mem (sp + 1960#64) 4).truncate 32 = Spend.coreFlagWord flags := by
    rw [input.2.2.2.1]
    simp [flagRegisters, BitVec.zeroExtend, BitVec.truncate]
  have stop := h.head.2.1
  rw [BitVec.add_assoc] at stop
  refine ⟨input.2.1, h.caller.saved.1, ?_, ?_, h.head.1, stop,
    h.caller.caller.2.2.2.2.1, ?_, fun _ => separate (by decide) (by decide) (by decide)⟩
  · rw [flagsWord]
    exact (Spend.coreFlagWord_masks flags).2.2.2.2.2.1
  · rw [flagsWord, cleanClear]
  intro _
  refine ⟨readable (by decide), ?_⟩
  obtain ⟨sig, _, _, _, _, _, _, lock, keep⟩ := h.source
  have first : ExternalAt true Core.SequenceWitness.address 8 :=
    ⟨⟨held (by decide), separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide),
      fun _ => separate (by decide) (by decide) (by decide)⟩,
      separate (by decide) (by decide) (by decide)⟩
  have last : ExternalAt true (Core.SequenceWitness.address + 8) 8 :=
    ⟨⟨held (by decide), separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide),
      fun _ => separate (by decide) (by decide) (by decide)⟩,
      separate (by decide) (by decide) (by decide)⟩
  rw [keep _ _ first, lock.frame.1 _ _ first.1, keep _ _ last, lock.frame.1 _ _ last.1]
  exact (flagMemory.cursors m empty sig ((Spend.keyHashLength size).le.trans (by decide))).2

/-- Both top choices reach the main destructor with EVAL_FALSE,
an unexpected witness, or success as determined by the original arguments. -/
theorem verifiedRoute (m : Memory) (empty : Bool) (size : hash.length = 20)
    (valid : flags.witness = true → flags.p2sh = true) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    VerifiedEval flags hash signature key ptr address array origin target u z done t ok →
    let yes := ok && (!flags.witness || empty)
    ∃ main, VerifiedRoute flags signature key array t main (pushStatus ok yes) yes := by
  intro supplied h
  cases ok
  · exact h.falseRoute size
  exact h.trueRoute size (keyHashTemplates h.source size) (verifiedInputs m empty size h) valid

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
