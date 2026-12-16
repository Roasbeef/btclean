import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireDeferSent
import BtcLean.Impl.ISA.Spend.KeyHashLegacyBodyWrittenRV64

/-!
  # The linked RV64 signing buffer return request

  Checked claims:
  * The body and two nil errors survive the checked deferred release call.
  * The actual argument words admit a nonblocking send on the same private channel.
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

open BtcLean.Serialize BtcLean.Impl.ISA.RV64

/-- Each continuation receives the same reached encoder state after
every choice of the lock-time writer stack. -/
theorem RVBodyWrittenThrough.advance
    {P Q : Word → State → State → State → State → State → Prop}
    (path : RVBodyWrittenThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w b x d v : State},
      BodyReturned x.mem tx i hash signature.data method ptr v →
      P ptr w b x d v → Q ptr w b x d v) :
    RVBodyWrittenThrough tx i input hash signature key method verdict Q := by
  unfold RVBodyWrittenThrough at path ⊢
  apply RVOutputsWrittenThrough.advance path
  intro ptr w b x d s done children scratch
  obtain ⟨v, update, state, rest⟩ := children scratch
  exact ⟨v, update, state, more state rest⟩

/-- The checked deferred release invokes the actual send helper on
the original buffer, before consuming any runtime response. -/
def RVDeferThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → State → Prop) : Prop :=
  RVBodyWrittenThrough tx i input hash signature key method verdict fun ptr w b x d v =>
    ∃ s, CheckedTrace permissions v s ∧ ∃ size : hash.length = 20,
      let body := LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
      ReleaseRequest x.mem method (Codec.encode body) s ∧ next ptr w b x d s

/-- The nonblocking send entry retains both the complete encoded body
and the measured slice in its own sender argument. -/
def RVLegacyDefer (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVDeferThrough tx i input hash signature key method verdict fun _ _ _ _ _ s =>
    s.pc = btcdRV64SelectSendBase ∧ s.regs 1 = btcdRV64TxEncodeDeferBase + 52 ∧
    SerializerChannel.Send s.mem btcdRV64BinarySerializer (s.regs 11) (s.regs 10)
      none 1 (some SerializerChannel.buffer) ∧ ∃ size : hash.length = 20,
      let body := LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
      ShaStream.At s.mem hashPtr (Codec.encode body)

/-- The actual measured closure and its 48-byte frame carry the
complete body stream and the original channel into the runtime call. -/
theorem rvLegacyDefer (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyDefer tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyBodyWritten bounds ordered selected spent unlock locking size same
    passed last regular
  unfold RVLegacyBodyWritten at path
  unfold RVLegacyDefer RVDeferThrough
  apply RVBodyWrittenThrough.advance path
  intro ptr w b x d v done _
  obtain ⟨t, first, call⟩ := done.release
  obtain ⟨u, second, state⟩ := call.enter
  obtain ⟨s, last, req⟩ := state.request
  exact ⟨s, first.trans (second.trans last), size, req, req.pc, req.ret, req.put, size,
    req.ready.stream⟩

/-- The same measured send request follows from block membership and weight. -/
theorem rvLegacyDefer_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyDefer tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyDefer (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
