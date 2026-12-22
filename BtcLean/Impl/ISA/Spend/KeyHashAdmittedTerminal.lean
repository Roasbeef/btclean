import BtcLean.Impl.ISA.Spend.KeyHashAdmittedKey
import BtcLean.Impl.ISA.Spend.KeyHashVerifierTerminal

/-!
  # Parser and verifier returns for either admitted signature encoding

  After the key call, the same checked continuations apply to a strict
  signature and to any signature accepted with DERSIG clear. Failed parses
  set the public verdict without requiring a signature decision.

  Checked claims:
  * Both original parser entries return to the verifier constructor.
  * The selected parse errors return from Execute for every scratch reply.
  * Successful parses reach the original signing branch.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script BtcLean.Secp256k1
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open SpendImages Tokenizer

set_option maxRecDepth 65536

variable {mr mx rl rr xl xr : Memory} {flags : Flags} {tx : Tx}
  {i : Nat} {input : TxIn} {sig hash : List UInt8} {signature key : Token} {method : UInt8}
  {rv rz rf r p u a : Btcd.RiscV.State} {x xz xf g q v b : X86.State}

/-- Every admitted key call yields both measured parser returns. A parse
error on either target returns the independent signature-test result. -/
theorem AdmittedKey.terminal
    (admitted : AdmittedKey mr mx flags tx.body i signature key method p q u v a b)
    (enc : EncodingReached mr mx flags tx.body i signature key p q method u v)
    (parser : ParserReached mr mx flags tx.body i signature key r g p q)
    (calls : VerifierReached mr mx flags tx.body i sig signature key rf xf r g)
    (check : CheckReached mr mx flags tx.body i sig hash signature key rv x rz xz rl rr xl xr rf xf)
    (run : Returned mr mx flags tx.body i input sig (payToPubKeyHashScript hash) rv x)
    (seq : PushSequence sig [signature, key]) (size : hash.length = 20) :
    TerminalsReached mr mx flags tx.body i sig hash signature key method p q a b rf xf
      (keyHashSignature tx i hash signature.data key.data) := by
  have answers := admitted.answers enc parser calls run seq
  have replies := answers.returns parser run
  have choices := replies.choose parser calls check run seq size
  have records := choices.build parser calls run
  have routes := records.route parser calls check run
  have failed : ¬ (keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) →
      keyHashSignature tx i hash signature.data key.data = false := by
    intro bad
    apply keyHashSignature_failedParse
    by_cases good : keyParses key.data = true
    · exact Or.inr (Bool.eq_false_iff.mpr fun ok => bad ⟨good, ok⟩)
    exact Or.inl (Bool.eq_false_iff.mpr good)
  obtain ⟨rd, xd⟩ := run.digestImages
  constructor
  · apply routes.rvPath.continueWith
    rintro u ⟨w, y, c, d, j, k, result, choice, back, route, bits, retained⟩
    refine ⟨w, y, c, d, j, k, result, choice, back, route, bits, retained, ?_⟩
    have done := route.terminal back choice result parser.rvCall calls.rvCall check.rvPath rd size
    by_cases nil : j.regs 13 = 0
    · refine ⟨done.1, ?_⟩
      have arm := done.2
      rw [ite_eq_left nil] at arm ⊢
      exact arm
    rw [failed (mt done.1.mpr nil)]
    exact done
  apply routes.xPath.continueWith
  rintro u ⟨w, y, c, d, j, k, result, choice, back, route, bits, retained⟩
  refine ⟨w, y, c, d, j, k, result, choice, back, route, bits, retained, ?_⟩
  have done := route.terminal back choice result parser.xCall calls.xCall check.xPath
    run.xPath seq xd size
  by_cases nil : j.regs 7 = 0
  · refine ⟨done.1, ?_⟩
    have arm := done.2
    rw [ite_eq_left nil] at arm ⊢
    exact arm
  rw [failed (mt done.1.mpr nil)]
  exact done

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
