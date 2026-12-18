import SailExecuteKeyBuildThrough
import SailExecuteKeyReplyWitness

/-!
  # Nonempty verifier construction for every scratch choice

  Keep all seven choices and the exact parser and constructor
  returns in one history. The return words come from that history.

  Checked claims:
  * Every assignment reaches a paired constructor return.
  * Its observed tag and object agree with the two parsers.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend (keyParses signatureParses)

set_option maxRecDepth 65536

variable {tx : Tx} {coins : List Coin} {input : TxIn} {coin : Coin} {i : Nat} {h : List UInt8}
  {signature key : Script.Token} {P : State → UInt8 → Prop}

/-- The paired path starts at the same selected two pushes and uses
the actual parser return to construct the verifier or error. -/
def BuildRun (tx : Tx) (coins : List Coin) (i : Nat) (input : TxIn) (coin : Coin)
    (h : List UInt8) (signature key : Script.Token)
    (first second third left right keyScratch sigScratch : Memory) (d : State)
    (method : UInt8) : Prop :=
  ∃ t v w y b, ReplyRun tx coins i input coin h signature key
    first second third left right keyScratch sigScratch t v w method ∧ BuildPath t w y b d

/-- Every allowed choice of the prior scratch memories has a complete
paired constructor path to the original handler. -/
theorem ThroughBuild.witness
    (run : ThroughBuild tx coins i input coin h signature key P)
    (first second third left right keyScratch sigScratch : Memory) :
    ∃ d method, BuildRun tx coins i input coin h signature key
        first second third left right keyScratch sigScratch d method ∧ P d method := by
  obtain ⟨t, v, w, method, priorRun, y, b, d, path, next⟩ :=
    ThroughReply.witness run first second third left right keyScratch sigScratch
  exact ⟨d, method, ⟨t, v, w, y, b, priorRun, path⟩, next⟩

/-- The tag and object are the nil pair on a complete parse and
the measured error pair on either parser failure. -/
theorem BuildView.words {d : State} {body : TxBody} {method : UInt8}
    (view : BuildView d body i h signature key method) :
    let ok := keyParses key.data && signatureParses signature.data.dropLast
    d.regs 10 = (if ok then 0 else btcdRV64ErrorStringITabBase) ∧
    d.regs 11 = (if ok then 0 else btcdRV64ECDSAParseErrorBase) := by
  dsimp only
  split <;> rename_i arm
  · have pass := view.accepted.mpr (Bool.and_eq_true _ _ |>.mp arm)
    exact ⟨pass, (view.live pass).1⟩
  have err := view.failed (fun ok => arm ((Bool.and_eq_true _ _).mpr (view.accepted.mp ok)))
  exact ⟨err.1, err.2.1⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughBuild.witness
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.BuildView.words

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
