import BtcLean.Impl.ISA.X86.VerifySavedPairEncodingOutcome

/-!
  # The signature encoding verdict after a matched P2PKH commitment

  Every admitted matching comparison supplies the same signature
  and helper frame to the measured DER predicate. The independent
  test is on the body of the original signature before its hash type.

  Checked claims:
  * All admitted paths reach the exact DER failure or key success continuation.
  * Each matching input has a concrete execution at the selected endpoint.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.CheckSig

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

variable {input : TxIn} {coin : Coin} {left right : Script.Token}

open BtcLean.Secp256k1

/-- The encoding verdict keeps the original comparison, reached
request and selected machine endpoint on a single execution. -/
def EncodingRoute [Core.CallerMemory (BitVec 64)] (flags : Script.Flags)
    (hash signature key : List UInt8) (ptr address : Word) (s target u result : State) : Prop :=
  ∃ first, EncodingRequest flags hash signature key ptr address s target u first ∧
    EncodingOutcome flags hash signature key ptr address s first result

/-- All admitted matching comparisons reach the outcome selected
by the original consensus flags and measured signature bytes. -/
theorem reachEncoding (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ThroughCompare flags
      (flagMemory m empty input.scriptSig.code.val coin.output.scriptPubKey.code.val)
      input.scriptSig.code.val hash left.data right.data fun ptr address s target u =>
        ∃ result, EncodingRoute flags hash left.data right.data ptr address s target u result := by
  intro supplied
  apply (reachPush m empty flags seq pk size same).extend
  intro ptr address s call result target invoked out u _ _ _ reached
  obtain ⟨buffer, last, pushed⟩ := reached
  obtain ⟨first, request⟩ := pushed.encoding size (seq.bounds left (by simp)).2
  obtain ⟨endAt, path⟩ := request.resolve size
  exact ⟨endAt, first, request, path⟩

/-- A matching commitment has a concrete execution through the
interpreter return with status 23 or the successful key encoding
return. Both retain the original verifier and its saved pair. -/
theorem existsEncoding (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ∃ ptr address s target u result,
      EncodingRoute flags hash left.data right.data ptr address s target u result ∧
      Original flags left.data right.data s result.mem ∧
      if flags.derSig && !Der.isStrict left.data.dropLast then
        result.pc = coreAMD64VerifyScriptBase + 523 ∧ GetOp.Restored s.regs result.regs ∧
        result.regs 0 = 0 ∧ readLE result.mem (registers 9) 4 = 23
      else result.pc = coreAMD64EvalCheckSigBase + 685 ∧ result.regs 0 = 1 := by
  intro supplied
  obtain ⟨ptr, address, s, target, u, result, reached⟩ :=
    (reachEncoding m empty flags seq pk size same).witness
  refine ⟨ptr, address, s, target, u, result, reached, ?_⟩
  obtain ⟨_, _, _, path⟩ := reached
  split at path
  · rename_i bad
    obtain ⟨_, _, _, exit, saved⟩ := path
    rw [ite_eq_left bad]
    exact ⟨saved, exit.2.1, exit.2.2.2.1, exit.2.2.2.2.1, exit.2.2.2.2.2.2.1⟩
  rename_i good
  obtain ⟨_, ok, saved⟩ := path
  rw [ite_eq_right good]
  exact ⟨saved.1, ok.path.2.pc, ok.path.2.ok⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
