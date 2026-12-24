import BtcLean.Impl.ISA.X86.VerifyZeroKeyDerReturn
import BtcLean.Impl.ISA.X86.VerifyZeroKeyFalseReturn
import BtcLean.Impl.ISA.X86.VerifyZeroKeyVerifyPath

/-!
  # Every public return after an empty key in P2PKH

  The hash comparison selects EQUALVERIFY or CHECKSIG. CHECKSIG then
  rejects a bad signature encoding or leaves a false final item.

  Checked claims:
  * Every permitted hash and comparison response reaches a public return.
  * The status is 11, 23 or 2 as selected by the hash and signature.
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
open Eval.Checker

set_option maxRecDepth 65536

open Eval.Payload.Initial (zeroKeyItems)

variable {input : TxIn} {coin : Coin} {hash : List UInt8} {token : Script.Token}
  {flags : Script.Flags}

/-- The error word selected by the comparison and the signature
encoding, in the order in which Core performs the two checks. -/
def zeroKeyStatus (flags : Script.Flags) (hash signature : List UInt8) : Word :=
  if Hash160.hash160 [] = hash then
    if Script.Interpreter.checkSignatureEncoding flags signature = .error .sigDer then 23 else 2
  else 11

/-- The commitment to the empty key matched. A bad encoding leaves
through the interpreter's error exit. A permitted one receives false
from the checker, which becomes the final stack item. -/
def ZeroKeyChecked [Core.CallerMemory (BitVec 64)] (flags : Script.Flags)
    (hash signature : List UInt8) (origin target u evaluated final : State) : Prop :=
  if Script.Interpreter.checkSignatureEncoding flags signature = .error .sigDer then
    ZeroKeyEncodingRoute flags hash signature origin target u evaluated ∧
      ZeroKeyErrorReturn flags signature (Core.SequencePool.headers 4) evaluated final
  else
    ∃ entry back returned,
      ZeroKeyBadMethod flags hash signature origin target u entry back ∧
      Returns permissions back (· = returned) ∧
      ZeroKeyPost flags hash signature origin returned ∧
      ZeroKeyFalseResult flags hash signature origin returned evaluated ∧
      ZeroKeyFalseReturn flags signature evaluated final

/-- The reached comparison leads to the original caller on either
branch with false, the selected status and the saved registers. -/
def ZeroKeyOutcome [Core.CallerMemory (BitVec 64)] (flags : Script.Flags)
    (hash signature : List UInt8) (origin target u final : State) : Prop :=
  let array := Core.SequencePool.headers 4
  ∃ evaluated, Decided (flagRegisters flags) live evaluated.mem sp 0x6000 0x5000
      (zeroKeyStatus flags hash signature) false final ∧
    if Hash160.hash160 [] = hash then
      ZeroKeyChecked flags hash signature origin target u evaluated final
    else
      ∃ before, ZeroKeyBooleanTest hash signature array target u before ∧
        ZeroKeyRejected flags signature array origin before evaluated ∧
        ZeroKeyFailureReturn flags signature array evaluated final

/-- A mismatching commitment fails at EQUALVERIFY for every signature. -/
theorem rejectZeroKeyHash (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : ∃ op, Spend.ZeroKeyPush input.scriptSig.code.val token op)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (wrong : Hash160.hash160 [] ≠ hash) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ZeroKeyThroughCompare flags
      (flagMemory m empty input.scriptSig.code.val coin.output.scriptPubKey.code.val)
      input.scriptSig.code.val hash token.data fun origin target u =>
        ∃ final, ZeroKeyOutcome flags hash token.data origin target u final := by
  intro supplied
  apply (verifyZeroKeyCommitment m empty flags seq pk size).extend
  intro origin call result target invoked out u _ _ _ reached
  obtain ⟨start, ⟨before, test, _, source, branch⟩, _⟩ := reached
  rw [ite_eq_right wrong] at branch
  obtain ⟨final, exit, verdict⟩ := branch.finish source size
  refine ⟨final, start, ?_, ?_⟩
  · rwa [zeroKeyStatus, ite_eq_right wrong]
  rw [ite_eq_right wrong]
  exact ⟨before, test, branch, exit⟩

/-- A matching commitment with a rejected encoding returns status 23. -/
theorem rejectZeroKeyDer (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : ∃ op, Spend.ZeroKeyPush input.scriptSig.code.val token op)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 [] = hash)
    (bad : Script.Interpreter.checkSignatureEncoding flags token.data = .error .sigDer) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ZeroKeyThroughCompare flags
      (flagMemory m empty input.scriptSig.code.val coin.output.scriptPubKey.code.val)
      input.scriptSig.code.val hash token.data fun origin target u =>
        ∃ final, ZeroKeyOutcome flags hash token.data origin target u final := by
  intro supplied
  apply (reachZeroKeyEncoding m empty flags seq pk size same).extend
  intro origin call result target invoked out u _ _ _ reached
  obtain ⟨evaluated, route⟩ := reached
  have keep := route
  obtain ⟨_, _, source, path⟩ := route
  rw [ite_eq_left bad] at path
  obtain ⟨_, _, _, exit, caller⟩ := path
  obtain ⟨_, link, tls, restore, no, _, written, stack⟩ := exit
  obtain ⟨final, freed, verdict⟩ :=
    caller.finishFailure source size link tls restore no stack written
  refine ⟨final, evaluated, ?_, ?_⟩
  · rwa [zeroKeyStatus, ite_eq_left same, ite_eq_left bad]
  rw [ite_eq_left same, ZeroKeyChecked, ite_eq_left bad]
  exact ⟨keep, freed⟩

/-- A matching commitment with a permitted encoding returns status 2. -/
theorem rejectZeroKeyCheck (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : ∃ op, Spend.ZeroKeyPush input.scriptSig.code.val token op)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 [] = hash)
    (permitted : Script.Interpreter.checkSignatureEncoding flags token.data = .ok ()) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ZeroKeyThroughCompare flags
      (flagMemory m empty input.scriptSig.code.val coin.output.scriptPubKey.code.val)
      input.scriptSig.code.val hash token.data fun origin target u =>
        ∃ final, ZeroKeyOutcome flags hash token.data origin target u final := by
  intro supplied
  have good : Script.Interpreter.checkSignatureEncoding flags token.data ≠ .error .sigDer := by
    rw [permitted]
    exact nofun
  apply (rejectZeroKeyMethod m empty flags seq pk size same permitted).extend
  intro origin call result target invoked out u site _ _ reached
  obtain ⟨_, _, _, _, _, equal⟩ := site.prior.1
  obtain ⟨entry, back, failed⟩ := reached
  obtain ⟨returned, leave, post⟩ := failed.leave equal size
  obtain ⟨evaluated, eval⟩ := post.exit size
  obtain ⟨final, exit, verdict⟩ := eval.finish size
  refine ⟨final, evaluated, ?_, ?_⟩
  · rwa [zeroKeyStatus, ite_eq_left same, ite_eq_right good]
  rw [ite_eq_left same, ZeroKeyChecked, ite_eq_right good]
  exact ⟨entry, back, returned, failed, leave, post, eval, exit⟩

/-- On the installed scripts, every permitted hash and comparison
response reaches the checked public return for an empty key. -/
theorem verifyZeroKeyReturn (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : ∃ op, Spend.ZeroKeyPush input.scriptSig.code.val token op)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ZeroKeyThroughCompare flags
      (flagMemory m empty input.scriptSig.code.val coin.output.scriptPubKey.code.val)
      input.scriptSig.code.val hash token.data fun origin target u =>
        ∃ final, ZeroKeyOutcome flags hash token.data origin target u final := by
  by_cases same : Hash160.hash160 [] = hash
  · have two : Script.Interpreter.checkSignatureEncoding flags token.data = .ok () ∨
        Script.Interpreter.checkSignatureEncoding flags token.data = .error .sigDer := by
      rw [Script.Interpreter.checkSignatureEncoding]
      split
      · exact .inr rfl
      exact .inl rfl
    rcases two with good | bad
    · exact rejectZeroKeyCheck m empty flags seq pk size same good
    exact rejectZeroKeyDer m empty flags seq pk size same bad
  exact rejectZeroKeyHash m empty flags seq pk size same

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
