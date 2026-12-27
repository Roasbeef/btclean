import BtcLean.Impl.ISA.X86.InterpreterEvalNumber
import BtcLean.Impl.ISA.X86.InterpreterTapSigAddThrow
import BtcLean.Impl.ISA.X86.InterpreterTapSigningRuns

/-!
  # Tapscripts and numbers that are too long on x86-64

  Only a script that stops at a number that is too long needs the assumption
  about the C++ exception runtime.

  Checked claims:
  * `tapSigningNumber`: the three signature opcodes of a tapscript have the
    contract of the loop for all operands.
  * `evalTapscriptEvery`: EvalScript has the result of the reference
    interpreter on a tapscript whose checker objects are `TapSigning`. If the
    reference stops at a number that is too long, the exception runtime is
    needed.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (Context CheckContext)
open BtcLean.Secp256k1 (Point)

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs exec out table tx cache : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k cap : Nat} {rows : List StackRow} {u : State}
  {post : State → Prop} {ctx : CheckContext} {c : Context} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {weight : Int} {P : SchnorrPlaces} {input : TxIn}
  {output : TxOut} {annex : Option (List UInt8)} {leaf : Hash256}

/-- The three signature opcodes of a tapscript, for all operands. -/
theorem tapSigningNumber (throwing : Throwing p H F lib S base)
    (around : EvalAround p H lib S base start fs E table tx cache ctx c encode pair)
    (tap : c.sigVersion = .tapscript)
    (objects : TapSigning p H lib S base start E P ctx input output annex leaf c encode) :
    SigningNumber p H lib S base start fs E c mine 5 := by
  have plain : Spend.PlainChecker c.checker := by
    rw [objects.checker]
    exact Spend.signatureChecker_plain
  intro z op mem
  refine OpcodeRunIf.whole (tapSigningRuns around tap objects z op mem) ?_
  simp only [signingOpcodes, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with is | is | rfl
  · exact .of_ne fun _ _ _ => Spend.handle_checkSig_ne (.inl is) plain
  · exact .of_ne fun _ _ _ => Spend.handle_checkSig_ne (.inr is) plain
  · exact (tapSigAddThrow throwing (around.at_ z) tap plain).more (by decide)

/-- EvalScript has the result of the reference interpreter on every tapscript
whose checker objects are `TapSigning`. -/
theorem evalTapscriptEvery
    (around : EvalAround p H lib S base u.mem fs E table tx cache ctx c encode pair)
    (tap : c.sigVersion = .tapscript)
    (objects : TapSigning p H lib S base u.mem E P ctx input output annex leaf c encode)
    (entry : EvalEntry p H S base fs E exec out cap rows mine
      (k + (tapscriptNeed 5 E.code.length + wide rows.length)) u)
    (tapped : TapEntry u.mem E weight) (low : 0 ≤ weight) (high : weight < 2 ^ 63)
    (few : rows.length ≤ 4000000)
    (numbers : Script.eval c.flags c.sigVersion c.checker weight E.code (stackItems rows) =
      .error .invalidNumber → Throws p H lib S base)
    (next : ∀ v out cap rows', EvalDone p H S base u.mem fs E mine k
      (Script.eval c.flags c.sigVersion c.checker weight E.code (stackItems rows))
      out cap rows' v → Served p lib post v) : Served p lib post u := by
  by_cases bad : Script.eval c.flags c.sigVersion c.checker weight E.code (stackItems rows) =
      .error .invalidNumber
  · obtain ⟨F, throwing⟩ := numbers bad
    exact evalEveryTapscript throwing around (tapSigningNumber throwing around tap objects) entry
      tapped low high few next
  · exact evalTapscriptSigned around tap objects entry tapped low high few bad next

end BtcLean.Impl.ISA.X86.Interpreter
