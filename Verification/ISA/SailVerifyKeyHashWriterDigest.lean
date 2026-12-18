import SailVerifyKeyHashWriterMessageWitness
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeResumed

/-!
  # Pairing the two finalizers and the signing return

  Checked claims:
  * The original result fill, first hash, reset write,
    second hash and actual paired return resume the caller
    with all 32 measured digest bytes.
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

open Core.Legacy (outputCount)
open Core.Legacy (inputCount caller)
open BtcLean.Serialize


variable {bytes chunk hash signature : List UInt8} {s t u v w a b entry : State}
  {method : UInt8} {i j n : Nat} {ret : Word} {P Q : State → Prop}
  {body : TxBody} {tx : Tx} {input : TxIn} {coin : Coin} {token key : Script.Token}
  {size : hash.length = 20} {verdict : Bool} {ptr address array : Word}
  {next : State → State → Prop}
variable {coins : List Coin} {b : BtcLean.Block}
open Script.Sighash (isSingle)
variable {after : Continuation}

/-- The signer runs through its services, then retires the final
client segment including the real RET in both models. -/
def Returned (entry out : State) : Prop :=
  ∃ last, Paired entry last ∧ PairedReturnIn permissions Images last (· = out)

/-- A paired writer prefix followed by the finalizer path has
the same return instruction as the finalizer path alone. -/
theorem Returned.prepend (sent : Paired entry s) (ret : Returned s t) :
    Returned entry t := by
  obtain ⟨last, path, result⟩ := ret
  exact ⟨last, sent.trans path, result⟩

/-- The 32 live bytes at the caller's x10 are the actual legacy
hash returned by the two admitted finalizers. -/
theorem reads {value : Hash256} (post : MessagePost entry t value) :
    ShaReply.argument t.mem (t.regs 10) 32 = value.bytes := by
  rw [post.result]
  exact ShaReply.reads (by rw [Hash256.bytes, value.2]; rfl)
    (by rw [Hash256.bytes, value.2]; decide) post.bytes.contents

private theorem bounded :
    permissions.Within (withinImages permissions Images) := by
  refine ⟨fun x ex => ?_, fun _ h => h, fun _ h => h⟩
  obtain ⟨a, code, part, lo, hi⟩ := ex.2.2
  exact ⟨a, code, part, ex, lo, hi⟩

/-- All admitted finalizer replies reach the same checked return,
retaining both the installed images and the exact result slot. -/
theorem digest (images : Loaded permissions Images s.mem)
    (run : DigestThrough entry bytes s P)
    (step : ∀ t, Returned s t → Loaded permissions Images t.mem →
      MessagePost entry t (Script.Sighash.digest bytes) → P t → Q t) :
    DigestThrough entry bytes s Q := by
  obtain ⟨cleared, path, first⟩ := run
  refine ⟨cleared, path, ?_⟩
  apply finalize first
  intro reply request reset
  apply write reset
  intro back written second
  apply finalize second
  rintro last call ⟨before, out, trace, ret, issue, post, more⟩
  have full := (((clear path).trans request).trans written).trans call
  obtain ⟨kept, both⟩ := Path.paired images full
  have even := CoreSequence.aligned (checked trace) issue.1
  have loaded := (CoreSequence.paired kept (checked (trace.tail issue))).1
  refine ⟨before, out, trace, ret, issue, post,
    step out ⟨last, both even, ?_⟩ loaded post more⟩
  refine paired_end_closed VerifySequencePool.ordinary CoreSequence.gap kept
    ⟨before, out, trace.mono bounded, ret, ?_, rfl⟩
  obtain ⟨pc, op, n, dec, span, ok, edge⟩ := issue
  exact ⟨pc, op, n, dec, span.mono bounded.1, ok.mono bounded, edge⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.Returned.prepend
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.reads
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.digest

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer
