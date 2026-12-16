import BtcLean.Impl.ISA.Spend.KeyHashOrdinaryWitnessX86

/-!
  # Private scratch witnesses for the x86-64 ordinary signing path

  Checked claims:
  * Successful key parsing supplies a concrete signer, saved caller and actual checked return.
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

variable {method : UInt8} {verdict : Bool}

/-- The signer returns to the verifier on its original stack
through a checked continuation under the measured array grants. -/
def XSignerPath (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (j y : X86.State) : Prop :=
  let m := verifierMemory tx.body i input input.scriptSig.code.val hash
  ∃ (space : TxCopy.Buffers permissions tx.body) (s u v t a : X86.State),
    let access := hashAccess space.outputs.grant
    SignerOrigin tx i input hash signature key method j u ∧
    LegacyHashAt m tx.body i hash signature.data method j s u ∧ DriverReturned v t ∧
    X86.CheckedTrace access t a ∧ X86.Returns access a (· = y) ∧ SignerReturned u t y

/-- Instantiating every private scratch choice with zero supplies
a concrete signing return and continuation for the selected key. -/
theorem XSignerThrough.witness {next : X86.State → X86.State → Prop}
    (run : XSignerThrough tx i input hash signature key method verdict next)
    (passed : keyParses key.data = true) :
    ∃ j y, XSignerPath tx i input hash signature key method j y ∧ next j y := by
  let scratch : Memory := fun _ => 0
  unfold XSignerThrough XDriverThrough XSecondThrough XSumThrough XMessageThrough
    XTagWriterThrough XTagMethodThrough XTagBufferThrough XTagCallThrough XReleasedThrough
    XDeferThrough at run
  obtain ⟨_, _, _, _, _, _, prior⟩ := XBodyWrittenThrough.witness run passed
  obtain ⟨context, _, _, _, _, _, _, _, send⟩ := prior
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, tag⟩ :=
    send scratch
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, word⟩ := tag scratch
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, sum⟩ := word scratch
  obtain ⟨_, _, _, _, _, _, _, digest⟩ := sum scratch
  obtain ⟨_, _, _, _, _, t, _, _, _, _, j, s, u, v, a, y, origin, site, state, run, ret,
    returned, rest⟩ := digest scratch
  exact ⟨j, y, ⟨context.ctx.space, s, u, v, t, a, origin, site, state, run, ret, returned⟩, rest⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
