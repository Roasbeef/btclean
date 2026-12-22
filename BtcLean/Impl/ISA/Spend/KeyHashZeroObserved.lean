import BtcLean.Impl.ISA.Spend.KeyHashZeroAgreement

/-!
  # Public btcd observations for a key and a zero-length signature

  The input witness selects the constructor error or the later
  Execute error. Each original return exposes the Script verdict.

  Checked claims:
  * The selected callers return through their original links.
  * The error interfaces agree with the independent Script verdict.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open SpendImages Tokenizer

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {op : UInt8} {key : Token}
  {flags : Flags}

open TokenizerImages

/-- The original witness selects the observed pair of public returns.
Each path retains the checked trace to its own final state. -/
def GoZeroSignatureAt (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (op : UInt8) (key : Token) (rv : Btcd.RiscV.State) (x : X86.State)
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
    ∃ mr mx a b r g r₁ r₂ r₃ x₁ x₂ x₃ z w rl rr xl xr,
      Returned mr mx flags tx.body i input sig pk a b ∧
      ShaReached mr mx flags tx.body i sig hash ⟨op, []⟩ key a b r g ∧
      DigestReached mr mx flags tx.body i sig hash ⟨op, []⟩ key a b r g r₁ r₂ r₃ x₁ x₂ x₃ z w ∧
      ZeroRejected mr mx flags tx.body i sig hash op key a b z w rl rr xl xr rv x ok

/-- Both original public callers report the same verdict at the return
point selected by the transaction and flags. -/
structure GoZeroSignatureObserved (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (op : UInt8) (key : Token) (ok : Bool)
    (rv : Btcd.RiscV.State) (x : X86.State) : Prop where
  /-- These executions reach the two observed public states. -/
  engines : GoZeroSignatureAt flags tx i input coin hash op key rv x ok
  /-- Each returned control address names its original caller. -/
  pc : rv.pc = 0x5000 ∧ x.pc = 0x5000
  /-- The error interface at the selected entry point reports the verdict. -/
  abi : if flags.witness = true ∧ tx.inputWitness i ≠ [] then
    (rv.regs 11 == 0) = ok ∧ (x.regs 3 == 0) = ok
  else (rv.regs 10 == 0) = ok ∧ (x.regs 0 == 0) = ok

/-- The universal rejection supplies concrete public states with
both return addresses and the verdict in the relevant ABI slots. -/
theorem GoZeroSignature.witness
    (agreement : GoZeroSignature flags coins i tx input coin hash op key) :
    ∃ rv x, GoZeroSignatureObserved flags tx i input coin hash op key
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
    · rw [GoZeroSignatureAt, ite_eq_left early]
      exact ⟨mr, mx, path, nr, nx, cr, cx, bits⟩
    rw [ite_eq_left early]
    exact bits
  rw [ite_eq_right early] at run
  obtain ⟨mr, mx, a, b, r, g, first, _, _, sha, digest⟩ := run
  obtain ⟨z, w, reached, next⟩ := digest mr mr mr mx mx mx
  obtain ⟨rv, x, done⟩ := next mr mr mx mx
  refine ⟨rv, x, ?_, done.pc, ?_⟩
  · rw [GoZeroSignatureAt, ite_eq_right early]
    exact ⟨mr, mx, a, b, r, g, mr, mr, mr, mx, mx, mx, z, w, mr, mr, mx, mx, first, sha,
      reached, done⟩
  rw [ite_eq_right early]
  exact done.abi

/-- For a selected zero-length signature and key in a weight-bounded block,
both btcd binaries report the same false Script verdict to the caller. -/
theorem agree_go_zeroSignature_of_weight
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (push : ZeroSignaturePush input.scriptSig.code.val op key)
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (combo : flags.witness = true → flags.p2sh = true) :
    GoZeroSignature flags coins i tx input coin hash op key ∧
    ∃ rv x, GoZeroSignatureObserved flags tx i input coin hash op key
      (scriptCheck flags coins i tx) rv x := by
  have run := go_zeroSignature_of_weight weight member ordered selected spent push pk size combo
  exact ⟨run, run.witness⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
