import BtcLean.Impl.ISA.RV64.EngineWitnessCloneCopied
import BtcLean.Impl.ISA.Spend.KeyHashLegacyOutputsRV64

/-!
  # The ordinary RV64 signing path receives its copied transaction

  Checked claims:
  * After all four allocation replies and both copy loops, the
    checked return restores the signing frame and the two new slices.
  * The selected input, signing script and original transaction remain
    available in the same memory before the input edits.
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

/-- Extend the checked output loop with a proof about the same signing
call, full output prefix and exit, under the original scratch choices. -/
theorem RVOutputThrough.advance {P Q : Word → State → State → Prop}
    (path : RVOutputThrough tx i input hash signature key method verdict P)
    (more : ∀ {j s u v t c w y : State},
      LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
        tx.body i hash signature.data method j s u →
      SigningCut u v 116 →
      StripReturned (u.regs 10) (keyHashCode hash signature.data) v t →
      CloneAt tx.body i method (u.regs 10) (keyHashCode hash signature.data) t c →
      CloneOutput tx.body i c.mem tx.body.outputs.val.length w →
      y.pc = btcdRV64ShallowCopyTxBase + 628 → y.regs = w.regs → y.mem = w.mem →
      P (u.regs 10) c y → Q (u.regs 10) c y) :
    RVOutputThrough tx i input hash signature key method verdict Q := by
  unfold RVOutputThrough RVInputThrough RVCloneThrough at path ⊢
  apply RVHashThrough.advance path
  rintro actual _ _ _ _ site ⟨eq, v, k, start, t, c, a, cut, call, run, frame, walk, exit,
    filtered, entry, ask, info, space, before⟩
  subst actual
  refine ⟨rfl, v, k, start, t, c, a, cut, call, run, frame, walk, exit, filtered,
    entry, ask, info, space, ?_⟩
  intro first second third fourth
  obtain ⟨b, u, v, s, x, y, z, w, d, e, launch, cursor, init, steps, full,
    outputs, keep, localTx, copied, grants, q, j, last, setup, beginRows, rows, done,
    step, test, regs, mem, pass⟩ := before first second third fourth
  exact ⟨b, u, v, s, x, y, z, w, d, e, launch, cursor, init, steps, full,
    outputs, keep, localTx, copied, grants, q, j, last, setup, beginRows, rows, done,
    step, test, regs, mem, more site cut exit entry done test regs mem pass⟩

/-- The return to +136 carries the measured version, lock time, fresh
tables, their original records and the selected signing arguments. -/
def RVLegacyCopied (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVOutputThrough tx i input hash signature key method verdict fun ptr c y =>
    ∃ z, CloneCopied tx.body i method ptr (keyHashCode hash signature.data) c y z

/-- On the ordinary signing path every allocation and copy leads to
the checked transaction return with both original and copied records. -/
theorem rvLegacyCopied (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyCopied tx i input hash signature key method (scriptCheck .none coins i tx) := by
  unfold RVLegacyCopied
  apply RVOutputThrough.advance (rvLegacyOutputs bounds ordered selected spent unlock locking
    size same passed last regular)
  intro _ _ _ _ _ _ _ _ site cut exit entry full test regs mem _
  exact full.copied entry exit cut site selected rfl unlock size test regs mem

/-- The checked return holds under block weight and membership. -/
theorem rvLegacyCopied_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyCopied tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyCopied (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
