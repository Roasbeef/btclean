import BtcLean.Impl.ISA.RV64.CoreEvalDone
import BtcLean.Impl.ISA.RV64.CoreEvalEntry
import BtcLean.Impl.ISA.RV64.CoreEvalServices
import BtcLean.Impl.ISA.RV64.CoreEvalSpend
import BtcLean.Impl.ISA.Spend.SimpleScript

/-!
  # What VerifyScript uses of EvalScript on RV64

  VerifyScript runs EvalScript three times. Its proof needs only that
  EvalScript has the result of the reference on simple scripts.

  Checked claims:
  * This module states a contract. It has no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (SimpleScript)
open BtcLean.Script (SigVersion SpendContext)
open BtcLean.Secp256k1 (Point)
open CoreEval
open CoreSpend hiding Linked

/-- EvalScript has the result of the reference interpreter on every script
of data pushes and the opcodes of the single-key templates. -/
def EvalAgrees : Prop :=
  ∀ {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
    {cell exec out table tx cache : Word} {E : EvalCall} {mine : List (Word × Nat)}
    {k cap tokens : Nat} {rows : List StackRow} {u : State} {post : State → Prop}
    {ctx : SpendContext} {flags : Script.Flags} {version : SigVersion}
    {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64} {weight : Int},
    Services p H lib S base encode pair →
    EvalFixed p H lib S base u.mem cell E →
    EvalSpend p H S base E table tx cache ctx flags version →
    EvalEntry p H S base E exec out cap rows mine (k + 23 * tokens) u →
    SimpleScript tokens E.code → rows.length ≤ 1000 →
    (∀ v out cap rows', EvalDone p H S base u.mem E mine k
      (Script.eval flags version (ctx.signatureChecker none none) weight E.code (stackItems rows))
      out cap rows' v → Served p lib post v) → Served p lib post u

end BtcLean.Impl.ISA.RV64.CoreScriptHash
