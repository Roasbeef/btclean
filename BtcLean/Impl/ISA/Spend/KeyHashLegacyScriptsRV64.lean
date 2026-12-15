import BtcLean.Impl.ISA.RV64.EngineWitnessSigningProgress
import BtcLean.Impl.ISA.Spend.KeyHashLegacyCopiedRV64

/-!
  # RV64 legacy signing scripts at the mode test

  Checked claims:
  * The ordinary signing path installs the retained program only in
    the selected copied input and clears every other script header.
  * Both copied arrays, the original sequence numbers and all saved
    arguments survive to the checked mode selection at +360.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Impl.ISA.RV64.EngineWitness
open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

open BtcLean.Impl.ISA.SpendImages

variable {method : UInt8} {verdict : Bool}

/-- The same four allocation choices and copy return lead to the
complete script loop and its checked exit. -/
def RVScriptsThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → Prop) : Prop :=
  RVOutputThrough tx i input hash signature key method verdict fun ptr c y =>
    ∃ space : TxCopy.Buffers permissions tx.body, ∃ z a b w,
      CloneCopied tx.body i method ptr (keyHashCode hash signature.data) c y z ∧
      RV64.CheckedTrace permissions z a ∧
      SigningCursor tx.body i ptr (keyHashCode hash signature.data).length z 0 a ∧
      RV64.CheckedTrace space.outputs.grant a b ∧
      SigningCursor tx.body i ptr (keyHashCode hash signature.data).length z
        tx.body.inputs.val.length b ∧
      RV64.CheckedTrace permissions b w ∧ w.pc = btcdRV64CalcSignatureHashBase + 360 ∧
      w.regs = b.regs ∧ w.mem = b.mem ∧ next ptr c z b w

/-- At mode selection all scripts have been edited, with untouched sequences and outputs. -/
def RVLegacyScripts (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVScriptsThrough tx i input hash signature key method verdict fun ptr _ _ _ w =>
    SigningData tx.body i ptr (keyHashCode hash signature.data).length
      tx.body.inputs.val.length 0 0 w.mem

/-- Exactly the selected input retains the measured signing script
when the checked caller reaches its hash mode test. -/
theorem rvLegacyScripts (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyScripts tx i input hash signature key method (scriptCheck .none coins i tx) := by
  unfold RVLegacyScripts RVScriptsThrough
  apply RVOutputThrough.advance (rvLegacyCopied bounds ordered selected spent unlock locking
    size same passed last regular)
  rintro _ _ _ _ _ _ _ _ _ _ _ entry _ _ _ _ ⟨z, copied⟩
  obtain ⟨a, path, start⟩ := copied.cursor entry
  obtain ⟨b, run, full⟩ :=
    start.complete entry copied (List.getElem?_eq_some_iff.mp selected).choose
  obtain ⟨w, test, pc, regs, mem⟩ := full.exit entry copied
  refine ⟨entry.space, z, a, b, w, copied, path, start, run, full, test, pc, regs, mem,
    ?_⟩
  simpa only [mem] using full.data

/-- Weight and membership suffice for the ordinary script-editing path. -/
theorem rvLegacyScripts_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyScripts tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyScripts (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
