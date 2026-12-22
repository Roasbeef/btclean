import BtcLean.Impl.ISA.Spend.KeyHashFlagMismatch

/-!
  # Reading the two btcd error interfaces on a mismatch

  NewEngine returns an engine pointer followed by an error interface.
  Execute returns only the error. A nonempty unexpected witness selects
  the earlier pair of returns. A failed EQUALVERIFY selects the later pair.

  Checked claims:
  * Construction failure exposes nil engines and error 63 in both ABIs.
  * Execution failure exposes error 21 from the same two constructed engines.
  * The error tests at the selected return sites agree with Script.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature key : Token}
  {flags : Flags}

open TokenizerImages

/-- The selected witness determines which pair of btcd callers
observes the public errors. The late case retains the digest of the
original key and both checked executions on the returned engines. -/
def GoMismatchAt (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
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
    ∃ mr mx a b r g r₁ r₂ r₃ x₁ x₂ x₃ z w rl rr xl xr,
      Returned mr mx flags tx.body i input sig pk a b ∧
      ShaReached mr mx flags tx.body i sig hash signature key a b r g ∧
      DigestReached mr mx flags tx.body i sig hash signature key a b r g r₁ r₂ r₃ x₁ x₂ x₃ z w ∧
      Rejected mr mx flags tx.body i sig hash signature key a b z w rl rr xl xr rv x ok

/-- Both Go callers reach their return PCs with the error interface
in the appropriate ABI slots and the matching Script verdict. -/
theorem FourMismatch.goReturns
    (runs : FourMismatch flags coins i tx input coin hash signature key) :
    ∃ rv x, GoMismatchAt flags tx i input coin hash signature key rv x
      (scriptCheck flags coins i tx) ∧ rv.pc = 0x5000 ∧ x.pc = 0x5000 := by
  have engines := runs.2.1
  by_cases early : flags.witness = true ∧ tx.inputWitness i ≠ []
  · rw [ite_eq_left early] at engines
    obtain ⟨no, _, _, mr, mx, rv, x, path, ret, back, nr, nx, er, ex, cr, cx, _⟩ := engines
    refine ⟨rv, x, ?_, ret, back⟩
    unfold GoMismatchAt
    rw [ite_eq_left early]
    refine ⟨mr, mx, path, nr, nx, cr, cx, ?_⟩
    rw [er, ex, no]
    decide
  rw [ite_eq_right early] at engines
  obtain ⟨_, mr, mx, a, b, r, g, run, _, _, sha, digest⟩ := engines
  obtain ⟨z, w, reached, next⟩ := digest mr mr mr mx mx mx
  obtain ⟨rv, x, done⟩ := next mr mr mx mx
  refine ⟨rv, x, ?_, done.returned.1, done.returned.2.1⟩
  unfold GoMismatchAt
  rw [ite_eq_right early]
  exact ⟨mr, mx, a, b, r, g, mr, mr, mr, mx, mx, mx, z, w, mr, mr, mx, mx, run, sha,
    reached, done⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
