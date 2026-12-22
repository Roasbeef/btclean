import BtcLean.Impl.ISA.RV64.VerifyBackupDerRule
import BtcLean.Impl.ISA.RV64.VerifyBackupMethodFrame
import BtcLean.Impl.ISA.RV64.VerifyBackupHashImage
import BtcLean.Impl.ISA.RV64.VerifyKeyHashSelectedLocal

/-!
  # The witness condition and local signature check at RV64 hash entry

  The saved flag is read back from the virtual method's own frame. The
  two witness cursors refer to the same header as the original invocation.
  This predicts the verdict at the call site. The callee and the epilogue
  still need their own execution proofs.

  Checked claims:
  * The checked copies preserve the witness view and the original flag word.
  * The local check together with the witness gate equals the Script verdict.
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

open KeyHash (deleteFrame localTest)
open Core.Legacy (image)
open BtcLean.Secp256k1

/-- Read the checker's saved flag and the two cursors in its caller's
installed header, and combine the witness condition with the local test. -/
def expectedMethodVerdict (q : State) : Bool :=
  let mask := (readLE q.mem (deleteFrame + 200) 8).truncate 32
  localTest q && (mask &&& 2048 == 0 || readLE q.mem 0x4900 8 == readLE q.mem (0x4900 + 8) 8)

/-- The checker preserves the actual witness view and the original consensus word. -/
theorem methodWitness [supplied : Core.CallerMemory (BitVec 64)] {ctx : KeyHash.LoopFrame}
    {empty : Bool}
    (enc : KeyHash.AtEncoding hash left right ptr address array z first site ctx)
    (entered : KeyHash.Bip66.EnteredChecker flags hash left right ptr address array
      first.regs site v)
    (grant : KeyHash.CheckerAllocated hash left right ptr address array first.regs v a)
    (copy : KeyHash.CheckerTransferred hash left right ptr address array first.regs v.regs a b)
    (call : KeyHash.AtSignatureHash hash left right ptr address array first.regs v.regs
      method b q)
    (bound : left.length ≤ 520)
    (view : WitnessView permissions z.mem 0x4900 empty) :
    readLE q.mem (deleteFrame + 200) 8 = KeyHash.Bip66.argument flags ∧
      WitnessView permissions q.mem 0x4900 empty := by
  obtain ⟨invoked, reads, _⟩ := methodFrame enc entered grant copy call bound
  have bits : v.regs 9 = KeyHash.Bip66.argument flags :=
    entered.args.2.2.2.2.2.2.2.2.2.1
  refine ⟨call.memory.saved.2.2.2.1.trans bits, view.1, view.2.1, ?_⟩
  rw [reads _ _ (away (by decide)) (away (by decide)),
    reads (0x4900 + 8) 8 (away (by decide)) (away (by decide)), invoked.mem,
    KeyHash.sigMemory_read _ (away (by decide)) (away (by decide)),
    KeyHash.sigMemory_read (a := 0x4900 + 8) _ (away (by decide)) (away (by decide))]
  exact view.2.2

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {coins : List Coin}
  {block : BtcLean.Block}

/-- The selected hash arguments, local objects and saved witness condition
give exactly the same verdict as Script after the signature gate passed. -/
theorem methodVerdict [supplied : Core.CallerMemory (BitVec 64)]
    (call : KeyHash.AtSignatureHash hash signature.data key.data ptr address array first.regs
      v.regs method b q)
    (keep : Tokenizer.Keeps Core.Legacy.region (image tx.body i coin) q.mem)
    (bits : readLE q.mem (deleteFrame + 200) 8 = KeyHash.Bip66.argument flags)
    (view : WitnessView permissions q.mem 0x4900 (tx.inputWitness i).isEmpty)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (strict : flags.derSig = true → Der.isStrict signature.data.dropLast = true)
    (good : Spend.HasKeyShape key.data) (last : signature.data.getLast? = some method) :
    expectedMethodVerdict q = Script.scriptCheck flags coins i tx := by
  have test : localTest q = Script.scriptCheck .none coins i tx := by
    rw [call.local_eq good last (seq.bounds signature (by simp)).2, call.liveAt.2.1]
    exact Core.Legacy.Readback.agrees_of_weight weight member ordered selected spent seq pk size
      same keep call.memory.inputs.store.contents.1 (call.scriptStorage size)
      call.memory.inputs.code
  have allowed : (!flags.derSig || Der.isStrict signature.data.dropLast) = true := by
    cases bit : flags.derSig
    · rfl
    exact strict bit
  have bit : (KeyHash.Bip66.argument flags).truncate 32 &&& 2048 =
      (if flags.witness then 2048 else 0) := by
    simpa [KeyHash.Bip66.argument, BitVec.truncate, BitVec.zeroExtend] using
      (Spend.coreFlagWord_masks flags).2.2.2.2.2.1
  unfold expectedMethodVerdict
  dsimp only
  rw [bits, bit, view.2.2, test, Spend.scriptCheck_keyHashFlags flags ordered selected spent
    seq pk size, allowed, Bool.and_true]
  cases flags.witness <;> rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
