import BtcLean.Impl.ISA.Spend.KeyHashAdmittedReturned
import BtcLean.Impl.ISA.Spend.KeyHashSigningObservedRV64
import BtcLean.Impl.ISA.Spend.KeyHashSigningObservedX86

/-!
  # The two public btcd callers for admitted encodings

  The installed images supply the concrete scratch choices. The chosen
  CHECKSIG states keep their universal parser and signing continuations
  as well as the two measured returns.

  Checked claims:
  * One pair of public verdicts belongs to the selected constructor runs.
  * Both nil tests agree with the Script verdict for this input.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script BtcLean.Secp256k1
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open SpendImages Tokenizer

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature key : Token}
  {flags : Flags}

/-- The recorded btcd returns extend the same two constructor and
CHECKSIG calls, through the actual parser and signing branches. -/
def GoAdmittedAt (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (signature key : Token) (rv : Btcd.RiscV.State) (x : X86.State)
    (ok : Bool) : Prop :=
  let sig := input.scriptSig.code.val
  let pk := coin.output.scriptPubKey.code.val
  ∃ mr mx rv₀ x₀ r g z w rf xf t v p q method a b c d,
    Returned mr mx flags tx.body i input sig pk rv₀ x₀ ∧
    Observed mr mx flags tx.body i rv₀ x₀ ∧
    (flags.witness = true →
      readLE mr 0x4048 8 = word (tx.inputWitness i).length ∧
      readLE mx 0x4048 8 = word (tx.inputWitness i).length) ∧
    ShaReached mr mx flags tx.body i sig hash signature key rv₀ x₀ r g ∧
    DigestReached mr mx flags tx.body i sig hash signature key rv₀ x₀ r g mr mr mr mx mx mx z w ∧
    CheckReached mr mx flags tx.body i sig hash signature key rv₀ x₀ z w mr mr mx mx rf xf ∧
    VerifierReached mr mx flags tx.body i sig signature key rf xf t v ∧
    ParserReached mr mx flags tx.body i signature key t v p q ∧
    EncodingReached mr mx flags tx.body i signature key p q method a b ∧
    AdmittedKey mr mx flags tx.body i signature key method p q a b c d ∧
    SigningReachedAt mr mx flags tx.body i sig hash signature key method p q c d rf xf ok
      (RV64.EngineWitness.WithWitness.SigningReturned
        mr flags tx i sig hash signature key method ok rf)
      (X86.EngineWitness.WithWitness.SigningReturned
        mx flags tx i sig hash signature key method ok xf) ∧
    SigningObservedRV64 mr flags tx i sig hash signature key method ok p c rf rv ∧
    SigningObservedX86 mx flags tx i sig hash signature key method ok q d xf x

/-- Both public Execute callers receive the Script verdict from the
selected CHECKSIG executions without a parse or method hypothesis. -/
theorem AdmittedExecuted.witness
    (run : AdmittedExecuted flags coins i tx input coin hash signature key) :
    ∃ rv x, GoAdmittedAt flags tx i input coin hash signature key rv x
      (scriptCheck flags coins i tx) ∧ rv.pc = 0x5000 ∧ x.pc = 0x5000 ∧
      (rv.regs 10 == 0) = scriptCheck flags coins i tx ∧
      (x.regs 0 == 0) = scriptCheck flags coins i tx := by
  obtain ⟨_, _, _, mr, mx, u, y, r, g, first, fields, witness, sha, hashes⟩ := run
  obtain ⟨z, w, digest, checks⟩ := hashes mr mr mr mx mx mx
  obtain ⟨rf, xf, check, t, v, calls, p, q, parser, method, a, b, enc, c, d, requests, signed⟩ :=
    checks mr mr mx mx
  obtain ⟨rv, path, pc, bit⟩ := signed.observeRV64
  obtain ⟨x, route, back, nil⟩ := signed.observeX86
  exact ⟨rv, x, ⟨mr, mx, u, y, r, g, z, w, rf, xf, t, v, p, q, method, a, b, c, d, first,
    fields, witness, sha, digest, check, calls, parser, enc, requests, signed, path, route⟩,
    pc, back, bit, nil⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
