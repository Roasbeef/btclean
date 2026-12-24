import BtcLean.Impl.ISA.Spend.KeyHashZeroKeyRV64
import BtcLean.Impl.ISA.Spend.KeyHashZeroKeyX86

/-!
  # Both btcd callers reject a P2PKH spend with an empty public key

  The selected witness determines whether NewEngine reports the error
  or returns an engine to Execute. In the second case the two binaries
  can use unrelated scratch memory at every service call.

  Checked claims:
  * Every bounded signature push followed by an empty public key has
    the independent Script verdict on both linked targets.
  * The original constructor and both returned error interfaces belong
    to the same selected input and locking commitment.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open SpendImages Tokenizer TokenizerImages
open RV64.EngineWitness (window)

set_option autoImplicit false
set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature : Token} {op : UInt8}
  {flags : Flags}

/-- The selected input fails in both constructors or in both Execute
calls. Each error path retains its trace and the independent verdict.
The returned engines are fixed before choosing service scratch memory. -/
def GoZeroKey (flags : Flags) (coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (signature : Token) (op : UInt8) : Prop :=
  let sig := input.scriptSig.code.val
  let ok := scriptCheck flags coins i tx
  ok = false ∧
  if flags.witness = true ∧ tx.inputWitness i ≠ [] then
    UnexpectedWitness.Agreement flags coins i tx input coin
  else
    ∃ mr mx a b,
      Returned mr mx flags tx.body i input sig coin.output.scriptPubKey.code.val a b ∧
      Observed mr mx flags tx.body i a b ∧
      (flags.witness = true →
        readLE mr 0x4048 8 = word (tx.inputWitness i).length ∧
        readLE mx 0x4048 8 = word (tx.inputWitness i).length) ∧
      ∀ r₁ r₂ r₃ rl rr rs ra rb x₁ x₂ x₃ xl xr xs xa xb, ∃ rv x,
        RV64.EngineWitness.WithWitness.ZeroKeyExecuted mr flags i sig hash signature op a
          r₁ r₂ r₃ rl rr rs ra rb rv ok ∧
        X86.EngineWitness.WithWitness.ZeroKeyExecuted mx flags i sig hash signature op b
          x₁ x₂ x₃ xl xr xs xa xb x ok

/-- For the ordered spent coins of a transaction in a weight-bounded
block, both btcd targets reject the selected empty-key spend with the
Script verdict for every choice of service scratch memory. -/
theorem go_zeroKey_of_weight (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (push : ZeroKeyPush input.scriptSig.code.val signature op)
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (combo : flags.witness = true → flags.p2sh = true) :
    GoZeroKey flags coins i tx input coin hash signature op := by
  obtain ⟨failed, cases⟩ :=
    zeroKey_construct_of_weight weight member ordered selected spent push pk size combo
  refine ⟨failed, ?_⟩
  by_cases early : flags.witness = true ∧ tx.inputWitness i ≠ []
  · rw [ite_eq_left early] at cases ⊢
    exact cases
  rw [ite_eq_right early] at cases ⊢
  obtain ⟨mr, mx, a, b, built, seen, witness⟩ := cases
  refine ⟨mr, mx, a, b, built, seen, witness, ?_⟩
  rw [pk] at built
  intro r₁ r₂ r₃ rl rr rs ra rb x₁ x₂ x₃ xl xr xs xa xb
  obtain ⟨rv, r⟩ := built.executeZeroKeyRV64 push size r₁ r₂ r₃ rl rr rs ra rb
  obtain ⟨x, g⟩ := built.executeZeroKeyX86 push size x₁ x₂ x₃ xl xr xs xa xb
  rw [failed]
  exact ⟨rv, x, r, g⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
