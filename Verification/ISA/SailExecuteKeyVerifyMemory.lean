import SailExecuteKeyVerifyWitness

/-!
  # The selected caller after verification

  Keep both transaction views and both original stack slices
  through the paired comparison, runtime fields and epilogues.

  Checked claims:
  * The retained script items and nested transaction match the
    selected input at the Step return site.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (old live permissions)
open Spend (PushSequence keyHashLength)
open EngineWitness.KeyHash (FromConstructor verifierMemory verifierFits transactionKept
  VerifiedEqual)
open Execute (PushItem)
open NewEngine (SliceAt)

set_option maxRecDepth 65536

variable {i : Nat} {h : List UInt8} {signature key : Script.Token} {tx : Tx} {input : TxIn}
  {s out u v y z result : State} {left right : Memory}

/-- The same slots, both original script items and the selected
transaction are still present after both verifier returns. -/
structure CallerView (tx : Tx) (i : Nat) (input : TxIn) (h : List UInt8)
    (signature key : Script.Token) (heap : Memory) : Prop where
  /-- The engine retains the fixed fields from the actual constructor. -/
  fixed : FromConstructor (verifierMemory tx.body i input input.scriptSig.code.val h)
    i input.scriptSig.code.val h heap
  /-- The caller's transaction records retain their nested fields. -/
  caller : Spend.TxFixture.BodyAt heap 0x2000 i tx.body
  /-- The engine points to the same selected transaction. -/
  body : Spend.TxFixture.BodyAt heap (EngineWitness.window 0 + 8) i tx.body
  /-- The script stack contains two items. -/
  main : SliceAt heap (EngineWitness.window 0 + 288) (EngineWitness.window 2) 2 1003
  /-- The original signature and its slot survive. -/
  first : PushItem permissions live (verifierMemory tx.body i input input.scriptSig.code.val h)
    old (EngineWitness.window 2) 0xc000 0 0 input.scriptSig.code.val.length signature heap
  /-- The original key and its slot survive. -/
  second : PushItem permissions live (verifierMemory tx.body i input input.scriptSig.code.val h)
    old (EngineWitness.window 2) 0xc000 1 signature.byteSize
    input.scriptSig.code.val.length key heap

/-- The actual equality call supplies both copies of the
transaction after any admitted service effects. -/
theorem LiteralPath.afterDispatch (path : LiteralPath tx i input h signature key z v)
    (checked : VerifiedEqual (verifierMemory tx.body i input input.scriptSig.code.val h)
      input.scriptSig.code.val h signature key v s out u y left right)
    (exit : DispatcherExit y result)
    (bounds : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key]) (size : h.length = 20) :
    CallerView tx i input h signature key result.mem := by
  rw [exit.1.2.2.2.2.1]
  have fixed := path.fixed.throughHash checked.higher
  have kept := transactionKept checked.kept
  have body := Spend.TxFixture.bodyAt bounds selected rfl
    (unlock.pairLength.trans (by decide)) ((keyHashLength size).le.trans (by decide))
    verifierFits kept
  exact ⟨fixed, body, fixed.moved body kept, checked.main, checked.first, checked.second⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.LiteralPath.afterDispatch

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
