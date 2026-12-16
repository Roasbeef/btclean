import BtcLean.Impl.ISA.Spend.KeyHashLegacyOutputsWrittenX86
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireLockUpdate

/-!
  # The complete x86-64 signing body

  Checked claims:
  * The whole effective transaction is in SHA at the checked outer return.
  * The original pool and deferred release are still installed.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1 BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (old)
open BtcLean.Impl.ISA.X86.EngineWitness
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

variable {method : UInt8}

open BtcLean.Serialize

/-- The reached output exit and the original encoder entry share
their actual body and all intervening independent reply choices. -/
theorem XOutputsWrittenThrough.advance {verdict : Bool}
    {P Q : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop}
    (path : XOutputsWrittenThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w g x q s : X86.State},
      PoolImages q.mem → OutputsComplete tx i hash signature.data method ptr q s →
      P ptr w g x q s → Q ptr w g x q s) :
    XOutputsWrittenThrough tx i input hash signature key method verdict Q := by
  unfold XOutputsWrittenThrough XOutputWriterThrough XOutputCountThrough
    XInputsWrittenThrough XCountWrittenThrough at path ⊢
  apply XInputCountThrough.advance path
  intro ptr w g x r q t d entry _ _ _ children scratch
  obtain ⟨v, sent, ctx, ready, a, start, cur, inputs⟩ := children scratch
  refine ⟨v, sent, ctx, ready, a, start, cur, ?_⟩
  intro inputChoices
  obtain ⟨b, rows, full, count⟩ := inputs inputChoices
  refine ⟨b, rows, full, ?_⟩
  intro countChoice
  obtain ⟨c, update, y, first, cursor, outputs⟩ := count countChoice
  refine ⟨c, update, y, first, cursor, ?_⟩
  intro outputChoices
  obtain ⟨s, records, done, rest⟩ := outputs outputChoices
  exact ⟨s, records, done, more entry.images done rest⟩

/-- Append the lock time on an independent private stack and return
from the body writer to the pending release. -/
def XBodyWrittenThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XOutputsWrittenThrough tx i input hash signature key method verdict fun ptr w g x q s =>
    ∀ scratch, ∃ z, BodyUpdate tx i hash signature.data method ptr q scratch s z ∧
      BodyReturned tx i hash signature.data method ptr q z ∧ next ptr w g x q z

/-- Both nil error words and the exact transaction body appear on
return to the outer serializer with its release still armed. -/
def XLegacyBodyWritten (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XBodyWrittenThrough tx i input hash signature key method verdict fun _ _ _ _ _ z =>
    z.pc = btcdAMD64TxEncodeBase + 319 ∧ z.regs 0 = 0 ∧ z.regs 3 = 0 ∧
    ActiveDefer z.mem ∧ PoolImages z.mem ∧ ∃ size : hash.length = 20,
      let body := LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
      ShaStream.At z.mem hashPtr (Codec.encode body)

/-- The ordinary method returns to the outer serializer with the
entire independent transaction encoding in the current SHA state. -/
theorem xLegacyBodyWritten (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyBodyWritten tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyOutputsWritten bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyOutputsWritten at path
  unfold XLegacyBodyWritten XBodyWrittenThrough
  apply XOutputsWrittenThrough.advance path
  intro ptr w g x q s pool done _ scratch
  obtain ⟨z, steps, state⟩ := done.transmit pool scratch
  exact ⟨z, steps, state, state.pc, state.result.1, state.result.2, state.ctx.active,
    state.pool, size, state.ready.stream⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyBodyWritten_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyBodyWritten tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyBodyWritten (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
