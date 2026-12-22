import BtcLean.Impl.ISA.Spend.KeyHashConstructorSha
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagHashBack
import BtcLean.Impl.ISA.X86.EngineWitnessFlagHashBack

/-!
  # Both flagged btcd executions publish the selected key's HASH160

  Each target uses the existing SHA-256 and RIPEMD-160 services
  with independent scratch choices. The wrappers and hash handler
  execute checked instructions and return to Step on the same engine.

  Checked claims:
  * The original key supplies both digests after a leading OP_0.
  * Both third slots contain the same specified digest.
  * Both Step continuations receive a nil error with the complete
    stripped transaction and original consensus flags intact.
  * The selected caller establishes both paths without assuming the
    public key matches the spent output's commitment.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script BtcLean.Secp256k1
open BtcLean.Impl.Btcd.RiscV (Memory)
open RV64.EngineWitness (window)
open SpendImages Tokenizer

set_option maxRecDepth 65536

variable {mr mx : Memory} {flags : Flags} {body : TxBody} {i : Nat} {input : TxIn}
  {sig hash : List UInt8} {signature key : Token} {rv r : Btcd.RiscV.State} {x g : X86.State}

/-- The two linked handlers returned to Step with the same selected
digest on top of their respective live signature and public key. -/
structure DigestReached (mr mx : Memory) (flags : Flags) (body : TxBody) (i : Nat)
    (sig hash : List UInt8) (signature key : Token)
    (rv : Btcd.RiscV.State) (x : X86.State) (r : Btcd.RiscV.State) (g : X86.State)
    (r₁ r₂ r₃ x₁ x₂ x₃ : Memory) (z : Btcd.RiscV.State) (w : X86.State) : Prop where
  /-- The RV64 services and linked wrappers reached the original Step. -/
  rvHash : RV64.EngineWitness.WithWitness.ReturnedHash mr sig hash signature key rv r r₁ r₂ r₃ z
  /-- The x86-64 services and linked wrappers reached the original Step. -/
  xHash : X86.EngineWitness.WithWitness.ReturnedHash mx sig hash signature key x g x₁ x₂ x₃ w
  /-- Both Step continuations received a nil error from executeOpcode. -/
  resumed : z.pc = btcdRV64EngineStepBase + 214 ∧ z.regs 10 = 0 ∧ z.regs 11 = 0 ∧
    w.pc = btcdAMD64EngineStepBase + 331 ∧ w.regs 0 = 0 ∧ w.regs 3 = 0
  /-- Every digest byte agrees at the published array pointers. -/
  same : ∀ j, j < 20 → z.mem (window 4 + word j) = w.mem (window 4 + word j)
  /-- Both engines retain the same flags, index and stripped transaction. -/
  fields : ConstructorView mr z.mem flags i ∧ ConstructorView mx w.mem flags i ∧
    TxFixture.BodyAt z.mem (window 0 + 8) i body ∧ TxFixture.BodyAt w.mem (window 0 + 8) i body

/-- Both targets receive the same digest after hashing the
original second item for arbitrary hash service scratch. -/
theorem ShaReached.digestInitial
    (calls : ShaReached mr mx flags body i sig hash signature key rv x r g)
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x)
    (seq : InitialPushSequence sig [signature, key]) (r₁ r₂ r₃ x₁ x₂ x₃ : Memory) :
    ∃ z w, DigestReached mr mx flags body i sig hash signature key rv x r g
      r₁ r₂ r₃ x₁ x₂ x₃ z w := by
  obtain ⟨ri, xi⟩ := run.digestImages
  obtain ⟨z, hr⟩ := calls.rvSha.finishHash ri r₁ r₂ r₃
  obtain ⟨w, hx⟩ := calls.xSha.finishHashInitial xi seq x₁ x₂ x₃
  have rf := run.rvPath.view.after hr.fixed
  have xf := run.xPath.view.after hx.fixed
  refine ⟨z, w, hr, hx, ?_, ?_, rf, xf,
    run.rvCaller.embedded rf (RV64.EngineWitness.KeyHash.transactionKept hr.stack.kept),
    run.xCaller.embedded xf (X86.EngineWitness.KeyHash.transactionKept hx.stack.kept)⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rr⟩ := hr.path
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, xr⟩ := hx.path
    obtain ⟨_, pc, _, _, nil, val, _⟩ := rr
    exact ⟨pc, nil, val, xr.pc, xr.nil⟩
  intro j hj
  have bound : j < (Hash160.hash160 key.data).length := by rw [Hash160.hash160_length]; exact hj
  exact (hr.stack.digest j bound).trans (hx.stack.digest j bound).symm

/-- The two actual SHA requests reach identical published key digests
at the respective Step continuations for independent scratch choices. -/
theorem ShaReached.digest (calls : ShaReached mr mx flags body i sig hash signature key rv x r g)
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x)
    (seq : PushSequence sig [signature, key]) (r₁ r₂ r₃ x₁ x₂ x₃ : Memory) :
    ∃ z w, DigestReached mr mx flags body i sig hash signature key rv x r g
      r₁ r₂ r₃ x₁ x₂ x₃ z w := by
  exact ShaReached.digestInitial calls run (.inl seq) r₁ r₂ r₃ x₁ x₂ x₃

/-- Under the selected witness rule both engines publish the actual
key digest for all scratch choices, leaving the commitment comparison,
signature test and final verdict outstanding. -/
theorem digest_of_weight {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {coin : Coin}
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20)
    (combo : flags.witness = true → flags.p2sh = true)
    (allowed : flags.witness = true → tx.inputWitness i = []) :
    scriptCheck flags coins i tx =
      (scriptCheck .none coins i tx && (!flags.derSig || Der.isStrict signature.data.dropLast)) ∧
    ∃ mr mx rv x r g, Returned mr mx flags tx.body i input input.scriptSig.code.val
      coin.output.scriptPubKey.code.val rv x ∧ Observed mr mx flags tx.body i rv x ∧
      ShaReached mr mx flags tx.body i input.scriptSig.code.val hash signature key rv x r g ∧
      ∀ r₁ r₂ r₃ x₁ x₂ x₃, ∃ z w, DigestReached mr mx flags tx.body i input.scriptSig.code.val
        hash signature key rv x r g r₁ r₂ r₃ x₁ x₂ x₃ z w := by
  obtain ⟨rule, mr, mx, rv, x, r, g, run, observed, _, calls⟩ :=
    sha_of_weight weight member ordered selected spent seq pk size combo allowed
  refine ⟨rule, mr, mx, rv, x, r, g, run, observed, calls, ?_⟩
  rw [pk] at run
  exact calls.digest run seq

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
