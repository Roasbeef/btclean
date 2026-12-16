import BtcLean.Impl.ISA.RV64.EngineWitnessSigningReceiveState
import BtcLean.Impl.ISA.Spend.KeyHashLegacyPoolRV64

/-!
  # The selected RV64 encoder reaches its linked receive

  Checked claims:
  * The five saved arguments have their original values.
  * The empty pool relation uses the installed handle and actual zero destination.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Impl.ISA.RV64.EngineWitness
open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.Tokenizer

variable {method : UInt8} {verdict : Bool}

/-- Continue from the channel call in the original encoder frame. -/
def RVReceiveThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → Prop) : Prop :=
  RVPoolThrough tx i input hash signature key method verdict fun ptr w b x g =>
    ∃ k, ReceiveAt method g k ∧ next ptr w b x k

/-- The reached nonblocking request has its real return word and actual
arguments. Its destination is writable and initially nil. -/
def RVLegacyReceive (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVReceiveThrough tx i input hash signature key method verdict fun _ _ _ _ k =>
    k.pc = btcdRV64SelectRecvBase ∧ k.regs 1 = btcdRV64TxEncodeBase + 92 ∧
    k.regs 10 = serializerSP + 128 ∧ k.regs 11 = SerializerChannel.channel ∧
    SerializerSlots method k.mem ∧ RV64.Span permissions.writable (k.regs 10) 24 ∧
    SerializerChannel.Receive k.mem btcdRV64BinarySerializer (k.regs 10) (k.regs 11) none 0 none

/-- For each previous scratch choice, the installed channel handle
and the three zeroed slice words permit a private empty-pool response. -/
theorem rvLegacyReceive (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyReceive tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyPool bounds ordered selected spent unlock locking size same passed
    last regular
  unfold RVLegacyPool RVPoolThrough RVEncoderThrough RVCallbackThrough at path
  unfold RVLegacyReceive RVReceiveThrough RVPoolThrough RVEncoderThrough RVCallbackThrough
  apply RVTableThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ site cut exit entry copied ready writer _ _
    ⟨f, start, g, enc, pool, _⟩
  obtain ⟨k, call⟩ := enc.request pool
  have tail := writer.held.kept.trans enc.state.frame.kept
  have support := entry.stack.after (copied.kept.kept.trans (ready.frame.kept.trans tail))
  have runtime := site.runtime.after ((ready.kept entry copied exit cut).trans tail)
  have state := call.state enc pool support runtime
  exact ⟨f, start, g, enc, pool, k, state, call.pc, call.link, call.dst,
    call.arg.trans pool.channel, state.slots, state.write, state.empty⟩

/-- A block weight bound supplies the layout limits for the same receive. -/
theorem rvLegacyReceive_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyReceive tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyReceive (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
