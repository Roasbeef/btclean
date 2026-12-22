import BtcLean.Impl.ISA.Spend.KeyHashDerAgreement

/-!
  # A concrete pair of btcd callers for the DER rejection

  The ordinary path selects the installed images as the scratch values.
  That choice yields a concrete witness to the universal theorem while
  retaining every state from construction to the public nil test.

  Checked claims:
  * Both constructors return error 63 for a nonempty unexpected witness.
  * Otherwise both executions reach the original signature's typed error.
  * The two public nil tests report the same supplied verdict.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script BtcLean.Secp256k1
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature key : Token}
  {flags : Flags} {fault : DerFailure}

/-- Each caller reaches the observed public error at the point selected by
the actual witness, with one fixed fault for both signature checks. -/
def GoDerAt (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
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
  else
    ∃ fault mr mx rv₀ x₀ r g z w rf xf t v p q method a b c d,
      DerFailure.classify signature.data = some fault ∧
      Returned mr mx flags tx.body i input sig pk rv₀ x₀ ∧
      ShaReached mr mx flags tx.body i sig hash signature key rv₀ x₀ r g ∧
      DigestReached mr mx flags tx.body i sig hash signature key rv₀ x₀ r g mr mr mr mx mx mx z w ∧
      CheckReached mr mx flags tx.body i sig hash signature key rv₀ x₀ z w mr mr mx mx rf xf ∧
      VerifierReached mr mx flags tx.body i sig signature key rf xf t v ∧
      ParserReached mr mx flags tx.body i signature key t v p q ∧
      EncodingReached mr mx flags tx.body i signature key p q method a b ∧
      LengthReached mr mx flags tx.body i signature method p q a b c d ∧
      DerTerminal mr mx flags i signature method rf xf p q a b c d fault
        mr mr mr mx mx mx rv x ok

/-- For both Go binaries there is an observed return to the original
public caller with its own error object and the selected Script verdict. -/
theorem GoDer.witness
    (run : GoDer flags coins i tx input coin hash signature key) :
    ∃ rv x, GoDerAt flags tx i input coin hash signature key rv x
      (scriptCheck flags coins i tx) ∧ rv.pc = 0x5000 ∧ x.pc = 0x5000 := by
  unfold GoDer at run
  by_cases early : flags.witness = true ∧ tx.inputWitness i ≠ []
  · rw [ite_eq_left early] at run
    obtain ⟨no, _, _, mr, mx, rv, x, path, ret, back, nr, nx, er, ex, cr, cx, _⟩ := run
    refine ⟨rv, x, ?_, ret, back⟩
    unfold GoDerAt
    rw [ite_eq_left early]
    refine ⟨mr, mx, path, nr, nx, cr, cx, ?_⟩
    rw [er, ex, no]
    decide
  rw [ite_eq_right early] at run
  obtain ⟨fault, bad, mr, mx, u, y, r, g, first, _, _, sha, hashes⟩ := run
  obtain ⟨z, w, digest, checks⟩ := hashes mr mr mr mx mx mx
  obtain ⟨rf, xf, check, t, v, calls, p, q, parser, method, a, b, enc, c, d, length, exits⟩ :=
    checks mr mr mx mx
  obtain ⟨rv, x, done⟩ := exits mr mr mr mx mx mx
  refine ⟨rv, x, ?_, done.rvReturn.pc, done.xReturn.pc⟩
  unfold GoDerAt
  rw [ite_eq_right early]
  exact ⟨fault, mr, mx, u, y, r, g, z, w, rf, xf, t, v, p, q, method, a, b, c, d, bad,
    first, sha, digest, check, calls, parser, enc, length, done⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
