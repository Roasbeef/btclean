import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerCall

/-!
  # RV64 legacy transaction checker entry

  The same two-push spend determines the exact script code, both
  encoding returns, the relocated target and every argument of the
  indirect call. No assumption supplies a signature verdict.

  Checked claims:
  * reachChecker binds the real checked path to CheckECDSASignature.
  * existsChecker supplies an execution for every matching key.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The transaction checker entry belongs to one path from the
matching-key branch through pattern cleanup and both encoding tests. -/
structure AtChecker (hash signature key : List UInt8) (ptr address array : Word)
    (s t w : State) : Prop where
  /-- The real dispatch follows the two encoding returns. -/
  path : ∃ u v, AtEncoding hash signature key ptr address array s t u ∧
    Encoded hash signature key ptr address array t.regs u v ∧
    CheckedTrace permissions v w ∧ w.mem = v.mem ∧ GlobalRegs v.regs w.regs
  /-- The actual indirect transfer reaches the linked ECDSA method. -/
  pc : w.pc = coreRV64CheckECDSASignatureBase
  /-- The method receives the original checker, vectors and script code. -/
  args : CheckerArgs array w.regs
  /-- The method body is mapped at its entry address. -/
  mapped : Text.Mapped coreRV64CheckECDSASignatureBase coreRV64CheckECDSASignature w.mem
  /-- The executable permissions cover every byte of this pinned method. -/
  access : TextAccess permissions coreRV64CheckECDSASignatureBase
    coreRV64CheckECDSASignature.size
  /-- The exact bytes in both vectors and the caller's script remain available. -/
  memory : CodeMemory hash signature key ptr address array t.regs w.mem

/-- With a matching key, the original helper calls CheckECDSASignature
through the relocated table after both encoding functions return one. -/
theorem reachChecker {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash) :
    CheckSigThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array s => ∃ t w,
        AtChecker hash signature.data key.data ptr address array s t w) := by
  apply (reachEncodingSite seq pk size matchKey).extend
  rintro ptr address array s _ ⟨t, u, h⟩
  obtain ⟨pos, bound⟩ := seq.bounds signature (by simp)
  obtain ⟨v, checked⟩ := h.check size pos bound
  obtain ⟨w, steps, pc, args, mem, fixed, inputs⟩ := checked.dispatch size
  exact ⟨t, w, ⟨u, v, h, checked, steps, mem, fixed⟩, pc, args,
    inputs.image.mapped size (imageIndex coreRV64CheckECDSASignatureBase)
      rfl (by decide +kernel), executable .checkECDSA (by decide +kernel), inputs⟩

/-- Every matching pair admits a checked execution to the pinned
method with the original signature and public key. -/
theorem existsChecker {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash) :
    ∃ ptr address array s t w, AtChecker hash signature.data key.data ptr address array s t w :=
  (reachChecker seq pk size matchKey).witness

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
