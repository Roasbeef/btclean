import BtcLean.Impl.ISA.RV64.EngineWitnessSigningBodyEntry
import BtcLean.Impl.ISA.Spend.KeyHashLegacyScratchRV64

/-!
  # The selected RV64 caller enters the linked transaction body

  Checked claims:
  * The eight real arguments include the writer and the allocated buffer.
  * The linked entry still reads the effective preimage in its own memory.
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

/-- Extend the same selected transaction run through both runtime
answers in call order. The allocator has already supplied its fresh
area when the continuation uses the active encoder state. -/
theorem RVScratchThrough.advance {P Q : Word → State → State → State → State → Prop}
    (path : RVScratchThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w b x f g k a r : State} {second : Memory},
      TxCopy.Buffers permissions tx.body →
      ptr = (if signature.data = hash then deletionPtr else 0x9000) →
      EncoderAt tx i hash signature.data method ptr x f g →
      ReceiveAt method g k → ScratchGrant second a r → ScratchAt method k r →
      P ptr w b x r → Q ptr w b x r) :
    RVScratchThrough tx i input hash signature key method verdict Q := by
  unfold RVScratchThrough RVReceiveThrough RVPoolThrough RVEncoderThrough
    RVCallbackThrough at path ⊢
  apply RVTableThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ site _ _ entry _ _ _ _ _
    ⟨f, start, g, enc, pool, k, ask, rest⟩
  refine ⟨f, start, g, enc, pool, k, ask, ?_⟩
  intro first
  obtain ⟨e, a, receive, call, grant⟩ := rest first
  refine ⟨e, a, receive, call, ?_⟩
  intro second
  obtain ⟨r, fresh, state, prior⟩ := grant second
  exact ⟨r, fresh, state, more entry.space site.extent.1 enc ask fresh state prior⟩

/-- Continue from the linked body with the original transaction choice
and retained private scratch and allocation premises. -/
def RVBodyThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → Prop) : Prop :=
  RVScratchThrough tx i input hash signature key method verdict fun ptr w b x r =>
    ∃ d, SerializerBody x.mem tx i hash signature.data method ptr r d ∧ next ptr w b x d

/-- The real body call supplies the initial SHA state, writer method,
scratch buffer, deferred release and independently encoded preimage. -/
def RVLegacyBody (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVBodyThrough tx i input hash signature key method verdict fun _ _ _ _ d =>
    d.pc = btcdRV64TxEncodeBodyBase ∧ d.regs 1 = btcdRV64TxEncodeBase + 202 ∧
    Text.Mapped d.pc btcdRV64TxEncodeBody d.mem ∧
    d.regs 13 = 0 ∧ d.regs 14 = 1 ∧ d.regs 15 = SerializerChannel.buffer ∧
    d.regs 16 = 8 ∧ d.regs 17 = 8 ∧ ActiveDefer d.mem ∧ WriterWords d.mem (d.regs 11) ∧
    HashInitial d.mem (d.regs 12) ∧ BodyMessage tx i hash signature.data method d

/-- For the selected ordinary method and each pair of private stacks,
the measured body call retains the exact independent transaction input. -/
theorem rvLegacyBody (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyBody tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyScratch bounds ordered selected spent unlock locking size same passed
    last regular
  unfold RVLegacyScratch at path
  unfold RVLegacyBody RVBodyThrough
  apply RVScratchThrough.advance path
  intro ptr w b x f g k a r second space store enc ask _ state _
  obtain ⟨d, body⟩ := state.enter enc ask space store
  have mapped := (SigningSerial.bodyMethod body.linked).1
  rw [← body.call.pc] at mapped
  exact ⟨d, body, body.call.pc, body.call.link, mapped, body.call.mode.1, body.call.mode.2,
    body.call.slice.1, body.call.slice.2.1, body.call.slice.2.2, body.active, body.words,
    body.initial, body.message⟩

/-- Block weight supplies the same bounds on the encoder and working arrays. -/
theorem rvLegacyBody_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyBody tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyBody (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
