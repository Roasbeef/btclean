import BtcLean.Impl.ISA.Spend.KeyHashGoAgreement
import BtcLean.Impl.ISA.Spend.KeyHashAdmittedObserved
import BtcLean.Impl.ISA.Spend.KeyHashDerObserved
import BtcLean.Impl.ISA.Spend.KeyHashFlagMismatchObserved

/-!
  # Public btcd observations for every two-push key-hash spend

  The witness determines whether the public caller observes NewEngine
  or Execute. The error interface occupies a different register pair
  at each entry point. The selected paths retain both measured returns.

  Checked claims:
  * The caller PCs and error tests come from the selected paired execution.
  * Both nil tests give the Script verdict for the same input and coin.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script BtcLean.Secp256k1
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open SpendImages Tokenizer

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature key : Token}
  {flags : Flags}

/-- The actual witness, key digest and encoding decide which measured
paths return these two public states. -/
def GoKeyHashAt (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (signature key : Token) (rv : Btcd.RiscV.State) (x : X86.State)
    (ok : Bool) : Prop :=
  let sig := input.scriptSig.code.val
  let pk := coin.output.scriptPubKey.code.val
  if flags.witness = true ∧ tx.inputWitness i ≠ [] then
    ∃ mr mx, UnexpectedWitness.Returned mr mx flags i tx.body.inputs.val.length
      (tx.inputWitness i).length sig pk rv x ∧
      rv.regs 10 = 0 ∧ x.regs 0 = 0 ∧
      ErrorAt rv.mem (rv.regs 12) 63 0x5aa906 40 ∧ ErrorAt x.mem (x.regs 1) 63 0xad21c8 40 ∧
      (rv.regs 11 == 0) = ok ∧ (x.regs 3 == 0) = ok
  else if Hash160.hash160 key.data = hash then
    if flags.derSig = true ∧ Der.isStrict signature.data.dropLast = false then
      GoDerAt flags tx i input coin hash signature key rv x ok
    else GoAdmittedAt flags tx i input coin hash signature key rv x ok
  else GoMismatchAt flags tx i input coin hash signature key rv x ok

/-- Both original public callers report the same verdict at the return
point selected by the transaction and flags. -/
structure GoKeyHashObserved (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (signature key : Token) (ok : Bool)
    (rv : Btcd.RiscV.State) (x : X86.State) : Prop where
  /-- These executions reach the two observed public states. -/
  engines : GoKeyHashAt flags tx i input coin hash signature key rv x ok
  /-- Each returned control address names its original caller. -/
  pc : rv.pc = 0x5000 ∧ x.pc = 0x5000
  /-- The error interface at the selected entry point reports the verdict. -/
  abi : if flags.witness = true ∧ tx.inputWitness i ≠ [] then
    (rv.regs 11 == 0) = ok ∧ (x.regs 3 == 0) = ok
  else (rv.regs 10 == 0) = ok ∧ (x.regs 0 == 0) = ok

/-- The two selected callers expose the same public Script verdict
as their universal service continuations. -/
theorem GoKeyHash.witness (run : GoKeyHash flags coins i tx input coin hash signature key) :
    ∃ rv x, GoKeyHashObserved flags tx i input coin hash signature key
      (scriptCheck flags coins i tx) rv x := by
  unfold GoKeyHash at run
  by_cases early : flags.witness = true ∧ tx.inputWitness i ≠ []
  · rw [ite_eq_left early] at run
    obtain ⟨no, _, _, mr, mx, rv, x, path, ret, back, nr, nx, er, ex, cr, cx, _⟩ := run
    have bits : (rv.regs 11 == 0) = scriptCheck flags coins i tx ∧
        (x.regs 3 == 0) = scriptCheck flags coins i tx := by
      rw [er, ex, no]
      decide
    refine ⟨rv, x, ?_, ⟨ret, back⟩, ?_⟩
    · rw [GoKeyHashAt, ite_eq_left early]
      exact ⟨mr, mx, path, nr, nx, cr, cx, bits⟩
    rw [ite_eq_left early]
    exact bits
  rw [ite_eq_right early] at run
  by_cases same : Hash160.hash160 key.data = hash
  · rw [ite_eq_left same] at run
    by_cases bad : flags.derSig = true ∧ Der.isStrict signature.data.dropLast = false
    · rw [ite_eq_left bad] at run
      have full : GoDer flags coins i tx input coin hash signature key := by
        rw [GoDer, ite_eq_right early]
        exact run
      obtain ⟨rv, x, path, ret, back⟩ := full.witness
      refine ⟨rv, x, ?_, ⟨ret, back⟩, ?_⟩
      · rw [GoKeyHashAt, ite_eq_right early, ite_eq_left same, ite_eq_left bad]
        exact path
      rw [ite_eq_right early]
      rw [GoDerAt, ite_eq_right early] at path
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, done⟩ := path
      exact ⟨done.rvReturn.rejected, done.xReturn.rejected⟩
    rw [ite_eq_right bad] at run
    obtain ⟨rv, x, path, ret, back, bits⟩ := run.witness
    refine ⟨rv, x, ?_, ⟨ret, back⟩, ?_⟩
    · rw [GoKeyHashAt, ite_eq_right early, ite_eq_left same, ite_eq_right bad]
      exact path
    rw [ite_eq_right early]
    exact bits
  rw [ite_eq_right same] at run
  obtain ⟨_, mr, mx, a, b, r, g, first, _, _, sha, digest⟩ := run
  obtain ⟨z, w, reached, next⟩ := digest mr mr mr mx mx mx
  obtain ⟨rv, x, done⟩ := next mr mr mx mx
  refine ⟨rv, x, ?_, ⟨done.returned.1, done.returned.2.1⟩, ?_⟩
  · rw [GoKeyHashAt, ite_eq_right early, ite_eq_right same, GoMismatchAt, ite_eq_right early]
    exact ⟨mr, mx, a, b, r, g, mr, mr, mr, mx, mx, mx, z, w, mr, mr, mx, mx, first, sha,
      reached, done⟩
  rw [ite_eq_right early]
  exact done.verdict

/-- For every selected two-push P2PKH spend in a weight-bounded block,
both btcd binaries return the Script verdict at their public callers. -/
theorem agree_go_keyHash_of_weight (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (combo : flags.witness = true → flags.p2sh = true) :
    GoKeyHash flags coins i tx input coin hash signature key ∧
    ∃ rv x, GoKeyHashObserved flags tx i input coin hash signature key
      (scriptCheck flags coins i tx) rv x := by
  have run := go_keyHash_of_weight weight member ordered selected spent seq pk size combo
  exact ⟨run, run.witness⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
