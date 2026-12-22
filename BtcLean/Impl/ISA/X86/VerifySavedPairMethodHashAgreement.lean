import BtcLean.Impl.ISA.X86.VerifySavedPairMethodHashSelected
import BtcLean.Impl.ISA.X86.VerifyUnlockLegacyAgreement

/-!
  # The expected flagged verdict at the x86-64 hash request

  The linked checker has already passed the selected encoding rule.
  The saved flag word and witness pointer determine whether a nonempty
  witness would override the signature test. This readback specifies
  the expected verdict. The callee and verifier still have to return.

  Checked claims:
  * The saved witness pointer and mask recover the original witness condition.
  * The local signature test with that condition equals the flagged Script verdict.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (Keeps)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address : Word}
  {flags : Script.Flags} {origin target u t : State}

open Core.Legacy (checker image)
open VerifyWitness (sp)
open BtcLean.Secp256k1

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {method : UInt8}
  {block : BtcLean.Block} {coins : List Coin} {left right : Script.Token}

/-- The pointer saved by VerifyScript still names the installed witness
header at hash entry. Its cursors agree exactly for an empty input witness. -/
theorem SelectedHash.witnessHeader
    (h : SelectedHash flags tx i coin hash signature key ptr address method origin target u t)
    (size : hash.length = 20) :
    let w := readLE t.mem (sp + 1952#64) 8
    w = Core.SequenceWitness.address ∧
      (readLE t.mem w 8 == readLE t.mem (w + 8) 8) = (tx.inputWitness i).isEmpty := by
  let _supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  have saved : readLE t.mem (sp + 1952#64) 8 = 0x4900 := h.caller.1.1.caller.2.2.2.2.1
  refine ⟨saved, ?_⟩
  rw [saved]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, call⟩ := h.reached.path
  obtain ⟨sig, _, _, _, _, _, _, lock, keep⟩ := call.memory.source
  have first : External 0x4900 8 :=
    ⟨⟨held (by decide), separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide),
      fun _ => separate (by decide) (by decide) (by decide)⟩,
      separate (by decide) (by decide) (by decide)⟩
  have last : External (0x4900 + 8) 8 :=
    ⟨⟨held (by decide), separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide),
      fun _ => separate (by decide) (by decide) (by decide)⟩,
      separate (by decide) (by decide) (by decide)⟩
  rw [keep _ _ first, lock.frame.1 _ _ first.1, keep _ _ last, lock.frame.1 _ _ last.1]
  exact (flagMemory.cursors (image tx.body i coin) (tx.inputWitness i).isEmpty sig
    ((Spend.keyHashLength size).le.trans (by decide))).1

/-- The expected input verdict at hash entry combines the local
signature test with the saved witness flag and the two witness cursors. -/
def expectedMethodVerdict (t : State) : Bool :=
  let w := readLE t.mem (sp + 1952#64) 8
  let mask := (readLE t.mem (checkerSP + 184) 8).truncate 32
  signatureTest t && (mask &&& 2048 == 0 || readLE t.mem w 8 == readLE t.mem (w + 8) 8)

/-- The saved flag word and witness header give the exact witness
condition from the original transaction and Script flags. -/
theorem SelectedHash.expected
    (h : SelectedHash flags tx i coin hash signature key ptr address method origin target u t)
    (size : hash.length = 20) :
    expectedMethodVerdict t =
      (signatureTest t && (!flags.witness || (tx.inputWitness i).isEmpty)) := by
  have bit : (Eval.Consensus.argument flags).truncate 32 &&& 2048 =
      (if flags.witness then 2048 else 0) := by
    simpa [Eval.Consensus.argument, BitVec.truncate, BitVec.zeroExtend] using
      (Spend.coreFlagWord_masks flags).2.2.2.2.2.1
  unfold expectedMethodVerdict
  dsimp only
  rw [h.caller.2, bit, (h.witnessHeader size).2]
  cases flags.witness <;> rfl

/-- The expected signature check read from the copied key, shortened
signature and actual hash arguments equals the clear-flags Script verdict. -/
theorem SelectedHash.test
    (h : SelectedHash flags tx i coin hash left.data right.data ptr address method
      origin target u t)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (good : Spend.HasKeyShape right.data) :
    signatureTest t = Script.scriptCheck .none coins i tx := by
  let _supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, call⟩ := h.reached.path
  obtain ⟨storage, script⟩ := call.memory.legacyScript size
  have keep : Keeps Core.Legacy.region (image tx.body i coin) t.mem :=
    fun a ha => (call.memory.source.keepsLegacy size a ha).trans
      (witnessKeepsLegacy (image tx.body i coin) (tx.inputWitness i).isEmpty a ha)
  rw [signatureTest, call.call.saved.2.2.1, call.call.saved.2.2.2.2.1,
    h.args.2, methodRegister, h.args.1,
    Core.Legacy.Readback.checkLocal_eq good h.reached.last (seq.bounds left (by simp)).2
      call.memory.stack.storage.1 call.shorter h.reached.localKey]
  exact Core.Legacy.Readback.agrees_of_weight weight member ordered selected spent seq pk
    size same keep call.memory.stack.storage.1 storage script

/-- After a matching commitment and the selected DER rule pass, the
expected verdict read at the hash entry equals Script with the same flags. -/
theorem SelectedHash.agrees
    (h : SelectedHash flags tx i coin hash left.data right.data ptr address method
      origin target u t)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (strict : flags.derSig = true → Der.isStrict left.data.dropLast = true)
    (good : Spend.HasKeyShape right.data) :
    expectedMethodVerdict t = Script.scriptCheck flags coins i tx := by
  have allowed : (!flags.derSig || Der.isStrict left.data.dropLast) = true := by
    cases bit : flags.derSig
    · rfl
    exact strict bit
  rw [h.expected size, h.test weight member ordered selected spent seq pk size same good,
    Spend.scriptCheck_keyHashFlags flags ordered selected spent seq pk size, allowed, Bool.and_true]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
