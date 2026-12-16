import SailExecuteKeyRipemdLeave
import BtcLean.Impl.ISA.RV64.EngineWitnessLockedHash
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierReceiver

/-!
  # The selected caller resumes Step after HASH160

  The original dispatch supplies the protected Step link. The
  handler returns with the caller's three stack items and original
  transaction visible through both header addresses.

  Checked claims:
  * The paired returns restore the original Step state.
  * Both copies of the transaction header still point at the selected
    input vector and all surviving fields.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend (PushSequence keyHashLength keyHashParses)
open EngineWitness (Segment)
open EngineWitness.KeyHash (FromConstructor verifierMemory verifierInstalled verifierFits
  transactionKept PlacedHash PublishedStack HashKept AfterPublication HashRunAt)

set_option maxRecDepth 65536

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token} {tx : Tx}
  {input : TxIn} {coins : List Coin} {coin : Coin} {b c q : State}

/-- The saved link and protected engine fields restore the full
Step caller on the paired returns and the original client path. -/
theorem resume {initial : Memory} (place : PlacedHash b c)
    (start : HashRunAt initial i sig h signature key q)
    (held : HashKept q.mem c.mem)
    (stack : PublishedStack initial c.mem sig signature key) (size : h.length = 20)
    (ok : Segment.Installed initial
      (EngineWitness.DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    ∃ z, HashExits c z ∧ AfterPublication initial i sig h signature key c z := by
  obtain ⟨z, exits⟩ := exitHash place stack
    (EngineWitness.DigestLayout.codeIn ok 35 rfl (by decide +kernel))
    (EngineWitness.DigestLayout.reloadIn ok 37 rfl (EngineWitness.text 30 rfl (by decide +kernel)))
    (EngineWitness.DigestLayout.reloadIn ok 26 rfl (EngineWitness.text 24 rfl (by decide +kernel)))
    (held.step start)
  have ctx := EngineWitness.Split.parsed (data := 0x9000) (by decide) (by decide)
    (Spend.SplitFixture.lockingIn ok) (keyHashParses size)
    ((keyHashLength size).le.trans (by decide))
  rw [keyHashLength size] at ctx
  have finished := exits.client
  have resume := finished.after start held stack (EngineWitness.DigestLayout.setupIn ok).1
    (EngineWitness.DigestLayout.imageIn ok) ctx
  have same := finished.2.2.2.2.2.2
  exact ⟨z, exits, finished, same.symm ▸ stack, resume, q, start, same.symm ▸ held⟩

/-- The same selected caller has resumed with its original fields,
the published stack and the actual embedded transaction header. -/
structure Resumed (tx : Tx) (coins : List Coin) (i : Nat) (input : TxIn) (coin : Coin)
    (h : List UInt8) (signature key : Script.Token) (q c z : State) : Prop where
  /-- The hash handler started on the selected spend. -/
  selected : Selected tx coins i input coin h signature key q
  /-- All three paired returns have the actual intermediate targets. -/
  exits : HashExits c z
  /-- The checked client resumes after publishing HASH160. -/
  client : AfterPublication (verifierMemory tx.body i input input.scriptSig.code.val h)
    i input.scriptSig.code.val h signature key c z
  /-- The original constructor fields still hold in the engine and script pair. -/
  fixed : FromConstructor (verifierMemory tx.body i input input.scriptSig.code.val h)
    i input.scriptSig.code.val h z.mem
  /-- The caller's complete transaction remains readable. -/
  caller : Spend.TxFixture.BodyAt z.mem 0x2000 i tx.body
  /-- The engine's own copied header refers to that same body. -/
  body : Spend.TxFixture.BodyAt z.mem (EngineWitness.window 0 + 8) i tx.body

/-- Every publication on this exact dispatch restores its Step
caller and both views of the supplied transaction. -/
theorem Selected.resume (start : Selected tx coins i input coin h signature key q)
    (bounds : Spend.TxLimits tx.body)
    (unlock : PushSequence input.scriptSig.code.val [signature, key]) (size : h.length = 20)
    (held : HashKept q.mem c.mem)
    (placed : Published (verifierMemory tx.body i input input.scriptSig.code.val h)
      input.scriptSig.code.val signature key b c) :
    ∃ z, Resumed tx coins i input coin h signature key q c z := by
  have valid := (List.getElem?_eq_some_iff.mp start.inputAt).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  obtain ⟨installed, _⟩ := verifierInstalled valid fit unlock size input
  obtain ⟨z, exits, client⟩ :=
    KeyFixture.resume placed.place start.client held placed.stack size installed
  have same := exits.client.2.2.2.2.2.2
  have fixed := start.paired.constructorKept.throughHash (next := z.mem) (same.symm ▸ held)
  have kept := transactionKept client.2.1.kept
  have body := Spend.TxFixture.bodyAt bounds start.inputAt rfl (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide)) verifierFits kept
  exact ⟨z, start, exits, client, fixed, body, fixed.moved body kept⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.resume
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Selected.resume

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
