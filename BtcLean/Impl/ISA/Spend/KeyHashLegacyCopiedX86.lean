import BtcLean.Impl.ISA.X86.EngineWitnessCloneOrigin
import BtcLean.Impl.ISA.Spend.KeyHashLegacyOutputsX86

/-!
  # Returning the cloned transaction to the signing routine

  Checked claims:
  * The ordinary signing path reaches +148 with both complete
    tables and the actual method, program and transaction.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1 BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (old window)
open BtcLean.Impl.ISA.X86.EngineWitness
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

variable {method : UInt8}

/-- The output continuation sees the actual signing site and
the final loop test under all four allocator choices. -/
theorem XOutputThrough.advance {verdict : Bool}
    {P Q : Word → X86.State → X86.State → X86.State → Prop}
    (path : XOutputThrough tx i input hash signature key method verdict P)
    (more : ∀ {j s u v t a b w y : X86.State},
      LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
        tx.body i hash signature.data method j s u →
      SigningCut u v 107 →
      StripReturned (u.regs 0) (keyHashCode hash signature.data) v t →
      CloneAt tx.body i method (u.regs 0) (keyHashCode hash signature.data) t a →
      CloneRequest tx.body a b → CloneOutput tx.body i a b tx.body.outputs.val.length w →
      y.pc = btcdAMD64ShallowCopyTxBase + 807 →
      y.regs = w.regs → y.fsBase = w.fsBase → y.mem = w.mem →
      P (u.regs 0) a b y → Q (u.regs 0) a b y) :
    XOutputThrough tx i input hash signature key method verdict Q := by
  unfold XOutputThrough XInputThrough XCloneThrough at path ⊢
  apply XHashThrough.advance path
  rintro _ _ mode _ _ site ⟨eq, v, k, s, y, t, cut, call, run, fs, mem, next, walk, exit,
    bp, link, read, a, b, entry, ask, types, space, before⟩
  subst mode
  refine ⟨rfl, v, k, s, y, t, cut, call, run, fs, mem, next, walk, exit,
    bp, link, read, a, b, entry, ask, types, space, ?_⟩
  intro first second third fourth
  obtain ⟨c, d, e, f, g, z, w, u, x, launch, cursor, init, trace, full, out, frame, fields,
    copied, grants, q, j, last, setup, beginRows, rows, done, step, pc, regs, tls, same, pass⟩ :=
    before first second third fourth
  exact ⟨c, d, e, f, g, z, w, u, x, launch, cursor, init, trace, full, out, frame, fields,
    copied, grants, q, j, last, setup, beginRows, rows, done, step, pc, regs, tls, same,
    more site cut exit entry ask done pc regs tls same pass⟩

/-- The complete transaction copy returns to signing with both
published arrays, their original sources and the signing data. -/
def XLegacyCopied (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XOutputThrough tx i input hash signature key method verdict fun ptr a b y =>
    ∃ z, CloneReturn tx.body y z ∧
      CloneCopied tx.body i method ptr (keyHashCode hash signature.data) a b z ∧
      TxFixture.BodyAt z.mem (window 0 + 8) i tx.body ∧
      TxCopy.InputPass z.mem tx.body i ptr (keyHashCode hash signature.data).length 0 0 ∧
      ∀ j (lt : j < tx.body.outputs.val.length),
        readLE z.mem (TxCopy.outputTable + word (8 * j)) 8 = TxCopy.outputRows + word (32 * j) ∧
        TxRecord.OutputAt z.mem (TxCopy.outputRows + word (32 * j))
          (TxFixture.outputScript tx.body j) tx.body.outputs.val[j]

/-- Every ordinary signing execution returns the eight copied fields
through the linked +148 caller with the original scripts still available. -/
theorem xLegacyCopied (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyCopied tx i input hash signature key method (scriptCheck .none coins i tx) := by
  unfold XLegacyCopied
  apply XOutputThrough.advance (xLegacyOutputs bounds ordered selected spent unlock locking
    size same passed last regular)
  intro j s u v t a b w y site cut exit entry start full pc regs tls mem _
  obtain ⟨z, ret⟩ := full.deliver entry start pc regs mem
  have addr : 0x9000 ≤ (u.regs 0).toNat ∧
      (u.regs 0).toNat + (keyHashCode hash signature.data).length ≤ 0x4070000 := by
    rw [site.extent.1, keyHashCode_length size]
    split <;> decide
  have copied := ret.copied entry start full tls mem addr
  exact ⟨z, ret, copied, copied.bodyAt entry start exit cut site selected rfl unlock size,
    copied.inputs.beginInputs entry.tx _ _, fun _ lt => copied.outputs.output entry.tx lt lt⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyCopied_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyCopied tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyCopied (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
