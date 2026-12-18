import SailExecuteKeyRouteThrough

/-!
  # Paired call witnesses for every scratch assignment

  The same two test states determine the branch and the actual
  argument passed to the linked callee.

  Checked claims:
  * Both selected calls are witnessed for the corresponding
      parser results and each choice of earlier scratch.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness.KeyHash (checkSigSP)
open Spend (keyParses signatureParses)

set_option maxRecDepth 65536

variable {tx : Tx} {coins : List Coin} {input : TxIn} {coin : Coin} {i : Nat} {h : List UInt8}
  {signature key : Script.Token} {P : State → State → UInt8 → Prop}

/-- The same parser responses supply both copies, their test and
the selected call in the paired semantics. -/
def RouteRun (tx : Tx) (coins : List Coin) (i : Nat) (input : TxIn) (coin : Coin)
    (h : List UInt8) (signature key : Script.Token)
    (first second third left right keyScratch sigScratch : Memory)
    (z r : State) (method : UInt8) : Prop :=
  ∃ d, BuildRun tx coins i input coin h signature key
    first second third left right keyScratch sigScratch d method ∧ RoutePath signature d z r

/-- Every prior scratch assignment reaches the selected method
or typed allocation through the paired handler. -/
theorem ThroughRoute.witness
    (run : ThroughRoute tx coins i input coin h signature key P)
    (first second third left right keyScratch sigScratch : Memory) :
    ∃ z r method, RouteRun tx coins i input coin h signature key
        first second third left right keyScratch sigScratch z r method ∧ P z r method := by
  obtain ⟨d, method, before, z, r, path, next⟩ :=
    ThroughBuild.witness run first second third left right keyScratch sigScratch
  exact ⟨z, r, method, ⟨d, before, path⟩, next⟩

/-- The actual destination, return link and first argument identify
the selected method invocation or script-error allocation. -/
def RouteWords (r : State) (ok : Bool) : Prop :=
  r.pc = (if ok then btcdRV64SigVerifierVerifyBase else btcdRV64NewObjectBase) ∧
  r.regs 1 = btcdRV64OpcodeCheckSigBase + (if ok then 2048 else 1996) ∧
  r.regs 10 = (if ok then checkSigSP + 432 else btcdRV64ScriptErrorTypeBase)

/-- The caller's observed words select the verifier exactly on
a successful parse of both original items. -/
theorem RouteView.words {z r : State} {body : TxBody} {method : UInt8}
    (view : RouteView z r body i h signature key method) :
    RouteWords r (keyParses key.data && signatureParses signature.data.dropLast) := by
  unfold RouteWords
  split <;> rename_i arm
  · have pass := view.accepted.mpr ((Bool.and_eq_true _ _).mp arm)
    obtain ⟨pc, link, _, _, arg, _⟩ := (view.verify pass).1
    exact ⟨pc, link, arg⟩
  have bad := view.issue (fun ok => arm ((Bool.and_eq_true _ _).mpr (view.accepted.mp ok)))
  obtain ⟨pc, link, _, _, arg, _⟩ := bad.2.1.1
  exact ⟨pc, link, arg⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughRoute.witness
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.RouteView.words

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
