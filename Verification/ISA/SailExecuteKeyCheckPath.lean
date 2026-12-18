import SailExecuteKeyCheckDispatch
import SailExecuteKeyVerifyMemory

/-!
  # The original spend at the paired CHECKSIG entry

  The retry through Step writes the new opcode ordinal. The
  last token charge is the only other update needed to recover
  the original engine and transaction view at the handler.

  Checked claims:
  * The paired call retains the two script items, original body
    and complete handler images.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open PushFixture (ram)
open Spend (PushSequence keyHashLength)
open EngineWitness.KeyHash (FromConstructor verifierMemory verifierInstalled verifierFits
  transactionKept VerifiedEqual CheckReady CheckSigCall CheckSigCode)

set_option maxRecDepth 65536

variable {i : Nat} {h : List UInt8} {signature key : Script.Token} {tx : Tx} {input : TxIn}
  {s t u v out result y : State} {left right : Memory}

/-- The matching caller, paired loop and final opcode dispatch all
use the same memory, signature and key. -/
structure CheckPath (tx : Tx) (i : Nat) (input : TxIn) (h : List UInt8)
    (signature key : Script.Token) (result a : State) : Prop where
  /-- The comparison is on the actual second push. -/
  same : Hash160.hash160 key.data = h
  /-- The nil handler result returns to Step and dispatches its next byte. -/
  call :
    let sig := input.scriptSig.code.val
    let m := verifierMemory tx.body i input sig h
    ∃ z, Advanced result z ∧ CheckReady m i sig h signature key result z ∧
      z.mem (0x9000 + word 24) = 172 ∧
      Relation.ReflTransGen (PairedIn ram DupImages) z a ∧
      CheckSigCall m i sig h signature key z a
  /-- The original constructor links and both script items are intact. -/
  caller : CallerView tx i input h signature key a.mem
  /-- The handler body and its stack helper are present at entry. -/
  code : CheckSigCode a.mem

/-- Every matching dispatcher return reaches the paired CHECKSIG
entry with the selected transaction and both original pushes. -/
theorem LiteralPath.check (path : LiteralPath tx i input h signature key t v)
    (lock : Locking (verifierMemory tx.body i input input.scriptSig.code.val h)
      i input.scriptSig.code.val h)
    (done : VerifiedEqual (verifierMemory tx.body i input input.scriptSig.code.val h)
      input.scriptSig.code.val h signature key v s out u y left right)
    (exit : DispatcherExit y result)
    (bounds : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (size : h.length = 20) (same : Hash160.hash160 key.data = h) :
    ∃ a, CheckPath tx i input h signature key result a := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  obtain ⟨ok, _⟩ := verifierInstalled valid fit unlock size input
  obtain ⟨_, _, _, _, _, _, _, _, _, earlier⟩ := path.call
  obtain ⟨z, advanced, ready, last, stored⟩ := lock.checkReady ok earlier done exit size same
  obtain ⟨a, trace, call⟩ := lock.checkDispatch ready last size
  have retained := path.afterDispatch done exit bounds selected unlock size
  have fixed : FromConstructor (verifierMemory tx.body i input input.scriptSig.code.val h)
      i input.scriptSig.code.val h z.mem := by
    rw [stored]
    exact retained.fixed.index _
  have current := fixed.checkSig call
  have kept := transactionKept call.2.1.2.2.kept
  have body := Spend.TxFixture.bodyAt bounds selected rfl
    (unlock.pairLength.trans (by decide)) ((keyHashLength size).le.trans (by decide))
    verifierFits kept
  exact ⟨a, same, ⟨z, advanced, ready, last, trace, call⟩,
    ⟨current, body, current.moved body kept, call.2.1.2.2.header,
      call.2.2.2.2.2.1, call.2.2.2.2.2.2.1⟩, call.loadedIn ok⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.LiteralPath.check

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
