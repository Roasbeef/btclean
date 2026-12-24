import BtcLean.Impl.ISA.Spend.KeyHashZeroKeyAgreement

/-!
  # The two btcd public returns for an empty public key

  NewEngine and Execute use different error registers. The selected
  witness determines which pair of registers the caller observes.

  Checked claims:
  * Both binaries return to the original callers with the same verdict.
  * Both public states retain the paths from the chosen transaction.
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

/-- Both executions follow the branch selected by the transaction's
original witness and reach the supplied public states. -/
def GoZeroKeyAt (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (signature : Token) (op : UInt8) (rv : Btcd.RiscV.State) (x : X86.State)
    (ok : Bool) : Prop :=
  let sig := input.scriptSig.code.val
  let pk := coin.output.scriptPubKey.code.val
  if flags.witness = true ∧ tx.inputWitness i ≠ [] then
    ∃ mr mx, UnexpectedWitness.Returned mr mx flags i tx.body.inputs.val.length
      (tx.inputWitness i).length sig pk rv x ∧
      rv.regs 10 = 0 ∧ x.regs 0 = 0 ∧
      ErrorAt rv.mem (rv.regs 12) 63 0x5aa906 40 ∧ ErrorAt x.mem (x.regs 1) 63 0xad21c8 40 ∧
      (rv.regs 11 == 0) = ok ∧ (x.regs 3 == 0) = ok
  else
    ∃ mr mx a b r₁ r₂ r₃ rl rr rs ra rb x₁ x₂ x₃ xl xr xs xa xb,
      Returned mr mx flags tx.body i input sig pk a b ∧
      RV64.EngineWitness.WithWitness.ZeroKeyExecuted mr flags i sig hash signature op a
        r₁ r₂ r₃ rl rr rs ra rb rv ok ∧
      X86.EngineWitness.WithWitness.ZeroKeyExecuted mx flags i sig hash signature op b
        x₁ x₂ x₃ xl xr xs xa xb x ok

/-- Both original public callers receive the same verdict from the
actual return site selected by the input and flags. -/
structure GoZeroKeyObserved (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (signature : Token) (op : UInt8) (ok : Bool)
    (rv : Btcd.RiscV.State) (x : X86.State) : Prop where
  /-- Both checked paths reach the observed public states. -/
  engines : GoZeroKeyAt flags tx i input coin hash signature op rv x ok
  /-- Each return restores its caller's instruction address. -/
  pc : rv.pc = 0x5000 ∧ x.pc = 0x5000
  /-- The original error interface at the chosen return site determines each verdict. -/
  abi : if flags.witness = true ∧ tx.inputWitness i ≠ [] then
    (rv.regs 11 == 0) = ok ∧ (x.regs 3 == 0) = ok
  else (rv.regs 10 == 0) = ok ∧ (x.regs 0 == 0) = ok

/-- Every universal empty-key agreement supplies two final states with
the Script verdict in the selected return registers. -/
theorem GoZeroKey.witness
    (agreement : GoZeroKey flags coins i tx input coin hash signature op) :
    ∃ rv x, GoZeroKeyObserved flags tx i input coin hash signature op
      (scriptCheck flags coins i tx) rv x := by
  have run := agreement.2
  by_cases early : flags.witness = true ∧ tx.inputWitness i ≠ []
  · rw [ite_eq_left early] at run
    obtain ⟨no, _, _, mr, mx, rv, x, path, ret, back, nr, nx, er, ex, cr, cx, _⟩ := run
    have bits : (rv.regs 11 == 0) = scriptCheck flags coins i tx ∧
        (x.regs 3 == 0) = scriptCheck flags coins i tx := by
      rw [er, ex, no]
      decide
    refine ⟨rv, x, ?_, ⟨ret, back⟩, ?_⟩
    · rw [GoZeroKeyAt, ite_eq_left early]
      exact ⟨mr, mx, path, nr, nx, cr, cx, bits⟩
    rw [ite_eq_left early]
    exact bits
  rw [ite_eq_right early] at run
  obtain ⟨mr, mx, a, b, built, _, _, execute⟩ := run
  obtain ⟨rv, x, r, g⟩ := execute mr mr mr mr mr mr mr mr mx mx mx mx mx mx mx mx
  refine ⟨rv, x, ?_, ⟨r.pc, g.pc⟩, ?_⟩
  · rw [GoZeroKeyAt, ite_eq_right early]
    exact ⟨mr, mx, a, b, mr, mr, mr, mr, mr, mr, mr, mr, mx, mx, mx, mx, mx, mx, mx, mx,
      built, r, g⟩
  rw [ite_eq_right early]
  exact ⟨r.verdict, g.verdict⟩

/-- Both linked btcd targets return the independent Script verdict on a
bounded signature push and a second push of the empty vector. -/
theorem agree_go_zeroKey_of_weight (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (push : ZeroKeyPush input.scriptSig.code.val signature op)
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (combo : flags.witness = true → flags.p2sh = true) :
    GoZeroKey flags coins i tx input coin hash signature op ∧
    ∃ rv x, GoZeroKeyObserved flags tx i input coin hash signature op
      (scriptCheck flags coins i tx) rv x := by
  have run := go_zeroKey_of_weight weight member ordered selected spent push pk size combo
  exact ⟨run, run.witness⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
