import BtcLean.Impl.ISA.X86.VerifySavedPairFailureFinish
import BtcLean.Impl.ISA.X86.VerifySavedPairEncodingRoute
import BtcLean.Impl.ISA.X86.VerifySavedPairMismatch

/-!
  # Flagged P2PKH rejection at the original VerifyScript return

  On a matching commitment the actual DER check measures the
  pushed signature without its hash type. DERSIG rejects a
  malformed encoding before any signature checker invocation.

  Checked claims:
  * Script rejects the selected input with DERSIG enabled.
  * The checked machine path returns false with status 23.
  * Both stacks, the thread and the caller belong to that path.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {input : TxIn} {coin : Coin} {left right : Script.Token}
  {hash : List UInt8} {tx : Tx} {i : Nat} {coins : List Coin}

open BtcLean.Secp256k1

/-- The same flagged operation takes the encoding error, releases
the active pair and any saved pair, and returns to its caller. -/
def DerReturn [Core.CallerMemory (BitVec 64)] (flags : Script.Flags)
    (hash signature key : List UInt8) (ptr address : Word)
    (s target u done : State) (verdict : Bool) : Prop :=
  ∃ endAt, EncodingRoute flags hash signature key ptr address s target u endAt ∧
    Original flags signature key s endAt.mem ∧
    FailureReturn flags signature key (Core.SequencePool.headers 4) ptr address endAt done ∧
    Decided (flagRegisters flags) live endAt.mem sp 0x6000 0x5000 23 verdict done

/-- The encoding failure uses the installed flag word and witness
header. Every admitted comparison reaches a public return. -/
def RejectsDer (m : Memory) (empty : Bool) (flags : Script.Flags)
    (sig pk hash signature key : List UInt8) (verdict : Bool) : Prop :=
  let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  let image := flagMemory m empty sig pk
  let r := flagRegisters flags
  r 1 = (Spend.coreFlagWord flags).zeroExtend 64 ∧
  r 2 = Core.SequenceWitness.address ∧ r 2 ≠ 0 ∧
  (readLE image (r 2) 8 == readLE image (r 2 + 8) 8) = empty ∧
  ThroughCompare flags image sig hash signature key fun ptr address s target u =>
    ∃ done, DerReturn flags hash signature key ptr address s target u done verdict

/-- Two complete pushes with a matching key hash and a malformed
DER signature are rejected by Script when DERSIG is set. The same
input and flag word yield a public VerifyScript rejection with
error 23 on each admitted comparison path. -/
theorem rejectDer (m : Memory) (flags : Script.Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (enabled : flags.derSig = true) (malformed : Der.isStrict left.data.dropLast = false) :
    Script.scriptCheck flags coins i tx = false ∧
      RejectsDer m (tx.inputWitness i).isEmpty flags input.scriptSig.code.val
        coin.output.scriptPubKey.code.val hash left.data right.data
        (Script.scriptCheck flags coins i tx) := by
  have reject : Script.scriptCheck flags coins i tx = false := by
    rw [Spend.scriptCheck_keyHashFlags flags ordered selected spent seq pk size]
    simp [enabled, malformed]
  let empty := (tx.inputWitness i).isEmpty
  let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  have small : coin.output.scriptPubKey.code.val.length ≤ 10000 := by
    rw [pk, Spend.keyHashLength size]
    decide
  obtain ⟨mask, witness, nonnull, cursors, _⟩ :=
    flagMemory.arguments m empty flags input.scriptSig.code.val small
  refine ⟨reject, mask, witness, nonnull, cursors, ?_⟩
  rw [reject]
  apply (reachEncoding m empty flags seq pk size same).extend
  intro ptr address s call result target invoked out u _ _ _ reached
  obtain ⟨endAt, route⟩ := reached
  have keep := route
  obtain ⟨_, _, src, path⟩ := route
  rw [ite_eq_left (by simp [enabled, malformed])] at path
  obtain ⟨_, _, _, exit, caller⟩ := path
  obtain ⟨_, link, tls, restore, no, _, written, stack⟩ := exit
  obtain ⟨done, freed, verdict⟩ := caller.finishFailure src size link tls restore no stack written
  exact ⟨done, endAt, keep, caller, freed, verdict⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
