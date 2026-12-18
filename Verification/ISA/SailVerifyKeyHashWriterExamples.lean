import SailVerifyKeyHashWriterCases

/-!
  # The actual SIGHASH_ALL digest and public status

  Checked claims:
  * Two concrete executions with the same 172-byte
    preimage and digest restore the public caller and
    return opposite Booleans with statuses zero and two.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

open VerifySplitFixture.KeyHash.LegacyWriter
open VerifySplitFixture.KeyHash.LegacyWriter.Modes
open Tokenizer (word)

set_option maxRecDepth 65536

open Spend.LegacyHashExample
open Core.SecpParse (Pair32 pointBytes pairBytes faithful_example)

/-- The checker consumes the measured digest on the exact paired
path that returns this Boolean and status to the public caller. -/
def AllResult (f : Fixture) (ok : Bool) (value : Word) (status : BitVec 32) : Prop :=
  ∃ left right entry atHash x final, Pair32 f.signature.data.dropLast left right ∧
    PublicRun pointBytes pairBytes f.tx 2 f.input f.coin f.hash f.signature f.key 1
      left right ok entry atHash x final ∧
    Modes.Sending entry f.tx.body 2 1 allPreimage atHash ∧
    ShaReply.argument x.mem (x.regs 10) 32 = allDigest ∧
    final.pc = 0x6200 ∧ GetOp.Restored regs final.regs ∧ final.regs 10 = value ∧
    (readLE final.mem 0x4000 4).truncate 32 = status

/-- With the concrete faithful representation a consistent
sequence of replies connects the writing caller and both returns. -/
theorem AllCase.caller {f : Fixture} {ok : Bool} (run : AllCase f ok) :
    AllResult f ok (if ok then 1 else 0) (if ok then 0 else 2) := by
  obtain ⟨_, msg, digestEq, left, right, pair, proof⟩ := run
  obtain ⟨entry, atHash, x, final, path, stream, data, result⟩ :=
    (proof _ _ faithful_example).witness
  rw [msg] at stream
  exact ⟨left, right, entry, atHash, x, final, pair, path, stream, data.trans digestEq, result⟩

/-- The one-byte signature change keeps the same coin and full
message. The actual public returns differ in both result words. -/
theorem allReturns :
    signedAll.coin = invalidAll.coin ∧ signedAll.signature.data ≠ invalidAll.signature.data ∧
    allPreimage.length = 172 ∧ (Script.Sighash.digest allPreimage).bytes = allDigest ∧
    AllResult signedAll true 1 0 ∧ AllResult invalidAll false 0 2 :=
  ⟨all_preimages.2.2.1, all_preimages.2.1, all_preimages.2.2.2, all_digest,
    allCases.1.caller, allCases.2.caller⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.AllCase.caller
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.allReturns

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer
