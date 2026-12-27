import BtcLean.Impl.ISA.RV64.CoreEvalEvery
import BtcLean.Impl.ISA.RV64.CoreEvalTapSigAddRuns

/-!
  # The signature opcodes of a tapscript on RV64

  The premise `SigningRuns` of `evalTapscript` holds in a tapscript call
  whose checker objects are `TapSigning`: OP_CHECKSIG and OP_CHECKSIGVERIFY
  make two requests and OP_CHECKSIGADD five. The other opcodes make at most
  402, so 402 bound every opcode of a tapscript.

  Checked claims:
  * `TapSigning.at_`: the checker objects hold wherever the reader stands.
  * `tapSigningRuns`: the three signature opcodes of a tapscript have the
    contract of the loop, wherever the reader stands, with 402 requests.
  * `evalTapscriptSigned`: EvalScript has the result of the reference
    interpreter on a tapscript whose checker objects are `TapSigning`,
    unless the reference stops at a number that is too long.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open CoreSpend hiding Linked
open BtcLean.Script (Context CheckContext)
open BtcLean.Secp256k1 (Point)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell exec out table tx cache : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k cap : Nat} {rows : List StackRow} {u : State}
  {post : State → Prop} {ctx : CheckContext} {c : Context} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {weight : Int} {P : SchnorrPlaces} {input : TxIn}
  {output : TxOut} {annex : Option (List UInt8)} {leaf : Hash256}

/-- The checker objects do not depend on the position of the reader. -/
theorem TapSigning.at_
    (h : TapSigning p H lib S base start E P ctx input output annex leaf c encode) (z : Word) :
    TapSigning p H lib S base start (E.at_ z) P ctx input output annex leaf c encode :=
  ⟨h.curve, h.checker, h.this, h.spend, h.even, h.hashed, h.hash, h.checked, h.present,
    h.annexed, h.init, h.single⟩

/-- The three signature opcodes of a tapscript, with 402 requests each. -/
theorem tapSigningRuns
    (around : EvalAround p H lib S base start cell E table tx cache ctx c encode pair)
    (tap : c.sigVersion = .tapscript)
    (objects : TapSigning p H lib S base start E P ctx input output annex leaf c encode) :
    SigningRuns p H lib S base start E c mine 402 := by
  intro z op mem
  simp only [signingOpcodes, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact OpcodeRun.more (tapCheckRun (around.at_ z) tap (objects.at_ z) false) (by decide)
  · exact OpcodeRun.more (tapCheckRun (around.at_ z) tap (objects.at_ z) true) (by decide)
  · exact OpcodeRun.more (tapSigAddRun (around.at_ z) tap (objects.at_ z)) (by decide)

/-- EvalScript has the result of the reference interpreter on a tapscript
whose checker objects are `TapSigning`, with 403 requests for each byte of
the script. -/
theorem evalTapscriptSigned
    (around : EvalAround p H lib S base u.mem cell E table tx cache ctx c encode pair)
    (tap : c.sigVersion = .tapscript)
    (objects : TapSigning p H lib S base u.mem E P ctx input output annex leaf c encode)
    (entry : EvalEntry p H S base E exec out cap rows mine
      (k + (tapscriptNeed 402 E.code.length + wide rows.length)) u)
    (tapped : TapEntry u.mem E weight) (low : 0 ≤ weight) (high : weight < 2 ^ 63)
    (few : rows.length ≤ 4000000)
    (numbers : Script.eval c.flags c.sigVersion c.checker weight E.code (stackItems rows) ≠
      .error .invalidNumber)
    (next : ∀ v out cap rows', EvalDone p H S base u.mem E mine k
      (Script.eval c.flags c.sigVersion c.checker weight E.code (stackItems rows))
      out cap rows' v → Served p lib post v) : Served p lib post u :=
  evalTapscript (fun _ mem => commonRuns mem) around (tapSigningRuns around tap objects) entry
    tapped low high few numbers next

end BtcLean.Impl.ISA.RV64.CoreEval
