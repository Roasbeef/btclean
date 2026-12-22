import BtcLean.Impl.ISA.Spend.KeyHashFlags
import BtcLean.Impl.ISA.X86.VerifySavedPairReturn
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupVerifyWitness

/-!
  # The flagged x86-64 public result for a mismatching key hash

  For the selected input we install the original two scripts,
  the consensus flag word and the witness emptiness bit. A hash
  mismatch terminates before signature verification, so neither
  a signature verdict nor a checker method is assumed.

  Checked claims:
  * Script rejects the same input for all consensus flags.
  * Every admissible path returns false at 0x5000 with error 11.
  * The saved and active releases precede the guard and public RET.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {input : TxIn} {coin : Coin} {left right : Script.Token}
  {hash : List UInt8} {tx : Tx} {i : Nat} {coins : List Coin}

/-- A mismatching commitment takes the failed Boolean test, returns to
the locking caller, releases each live stack and reports its verdict. -/
def MismatchReturn (flags : Script.Flags) (hash signature key : List UInt8)
    (ptr address : Word) (s target u done : State) (verdict : Bool) : Prop :=
  let array := Core.SequencePool.headers 4
  ∃ t endAt, BooleanTest hash signature key array ptr address target u t ∧
    Original flags signature key s t.mem ∧
    Rejected flags signature key array ptr address s t endAt ∧
    FailureReturn flags signature key array ptr address endAt done ∧
    Decided (flagRegisters flags) live endAt.mem sp 0x6000 0x5000 11 verdict done

/-- The chosen flag word and witness emptiness reach the supplied
caller. Every permitted comparison path has a public mismatch return. -/
def RejectsCommitment (m : Memory) (empty : Bool) (flags : Script.Flags)
    (sig pk hash signature key : List UInt8) (verdict : Bool) : Prop :=
  let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  let image := flagMemory m empty sig pk
  let r := flagRegisters flags
  r 1 = (Spend.coreFlagWord flags).zeroExtend 64 ∧
  r 2 = Core.SequenceWitness.address ∧ r 2 ≠ 0 ∧
  (readLE image (r 2) 8 == readLE image (r 2 + 8) 8) = empty ∧
  ThroughCompare flags image sig hash signature key fun ptr address s target u =>
    ∃ done, MismatchReturn flags hash signature key ptr address s target u done verdict

/-- For two complete pushes and a mismatching P2PKH commitment,
Script rejects the selected input under every consensus flag word.
The corresponding flagged VerifyScript invocation returns the same
verdict for every admitted hash and comparison response. -/
theorem rejectCommitment (m : Memory) (flags : Script.Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (wrong : Hash160.hash160 right.data ≠ hash) :
    Script.scriptCheck flags coins i tx = false ∧
      RejectsCommitment m (tx.inputWitness i).isEmpty flags input.scriptSig.code.val
        coin.output.scriptPubKey.code.val hash left.data right.data
        (Script.scriptCheck flags coins i tx) := by
  have clear := Spend.scriptCheck_keyHashReject ordered selected spent rfl pk seq size wrong
  have reject :=
    Spend.scriptCheck_keyHashFlags_reject flags ordered selected spent seq pk size clear
  let empty := (tx.inputWitness i).isEmpty
  let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  have small : coin.output.scriptPubKey.code.val.length ≤ 10000 := by
    rw [pk, Spend.keyHashLength size]
    decide
  obtain ⟨mask, witness, nonnull, cursors, _⟩ :=
    flagMemory.arguments m empty flags input.scriptSig.code.val small
  refine ⟨reject, mask, witness, nonnull, cursors, ?_⟩
  rw [reject]
  apply (verifyCommitment m empty flags seq pk size).extend
  intro ptr address s call result target invoked out u site _ _
  rintro ⟨endAt, ⟨t, test, original, decision⟩, _⟩
  rw [ite_eq_right wrong] at decision
  obtain ⟨_, _, _, _, _, handler⟩ := site.prior.1
  obtain ⟨done, path, verdict⟩ := decision.finish (handler.loaded size test.reads).1 size
  exact ⟨done, t, endAt, test, original, decision, path, verdict⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
