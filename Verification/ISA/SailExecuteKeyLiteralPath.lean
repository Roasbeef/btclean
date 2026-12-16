import SailExecuteKeyLiteralDispatch

/-!
  # The selected transaction at the paired equality handler

  Chain the two Step returns, the literal push and the charged
  handler entry. Reconstruct the transaction view from the selected
  input after the last dispatch.

  Checked claims:
  * Every HASH160 return reaches the equality handler with its two
    measured operands and both transaction views.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open PushFixture (ram)
open Spend (PushSequence keyHashLength)
open EngineWitness.KeyHash (FromConstructor verifierMemory verifierInstalled verifierFits
  transactionKept ReadyHash PushedHash EqualCall)

set_option maxRecDepth 65536

variable {i : Nat} {h : List UInt8} {signature key : Script.Token} {t c q : State} {tx : Tx}
  {input : TxIn} {coins : List Coin} {coin : Coin}

/-- A paired path from the returned digest slot to the equality
handler on the original unlocking and locking bytes. -/
structure LiteralPath (tx : Tx) (i : Nat) (input : TxIn) (h : List UInt8)
    (signature key : Script.Token) (t v : State) : Prop where
  /-- Both Step returns, the commitment push and the handler call share their states. -/
  call :
    let sig := input.scriptSig.code.val
    let m := verifierMemory tx.body i input sig h
    ∃ z w u, Advanced t z ∧ ReadyHash m i sig h signature key t z ∧
      Relation.ReflTransGen (PairedIn ram DupImages) z w ∧
      PushedHash m i sig h signature key z w ∧ Advanced w u ∧
      Relation.ReflTransGen (PairedIn ram DupImages) u v ∧
      EqualCall m i sig h signature key w v
  /-- The engine and script references survive both instructions. -/
  fixed : FromConstructor (verifierMemory tx.body i input input.scriptSig.code.val h)
    i input.scriptSig.code.val h v.mem
  /-- The transaction remains available at its caller address. -/
  caller : Spend.TxFixture.BodyAt v.mem 0x2000 i tx.body
  /-- The engine's transaction field also yields the same body. -/
  body : Spend.TxFixture.BodyAt v.mem (EngineWitness.window 0 + 8) i tx.body

/-- The selected HASH160 invocation advances through the paired
literal push and transfers control to the equality handler. -/
theorem Resumed.literal (done : Resumed tx coins i input coin h signature key q c t)
    (bounds : Spend.TxLimits tx.body)
    (unlock : PushSequence input.scriptSig.code.val [signature, key]) (size : h.length = 20) :
    ∃ v, LiteralPath tx i input h signature key t v := by
  have valid := (List.getElem?_eq_some_iff.mp done.selected.inputAt).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  obtain ⟨ok, _⟩ := verifierInstalled valid fit unlock size input
  have lock := done.selected.paired.locking valid fit unlock size ok
  obtain ⟨z, first, ready, keep⟩ := lock.ready done.client size
  obtain ⟨w, path, pushed, hold⟩ := lock.push ready size
  obtain ⟨u, v, next, entered, call, after⟩ := lock.equalDispatch pushed size
  have fixed := after (hold (keep done.fixed))
  obtain ⟨_, _, _, _, _, _, _, _, _, _, handler⟩ := call.1
  have kept := transactionKept handler.2.2.kept
  have body := Spend.TxFixture.bodyAt bounds done.selected.inputAt rfl
    (unlock.pairLength.trans (by decide)) ((keyHashLength size).le.trans (by decide))
    verifierFits kept
  exact ⟨v, ⟨z, w, u, first, ready, path, pushed, next, entered, call⟩,
    fixed, body, fixed.moved body kept⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Resumed.literal

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
