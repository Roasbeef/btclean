import SailExecuteKeyShaCopy

/-!
  # The paired RIPEMD-160 entry for the same SHA-256 reply

  Keep the selected caller and its actual SHA-256 state. Reuse the
  linked wrapper proof on the paired copy to recover its code,
  stack guard and digest from that caller.

  Checked claims:
  * Every scratch choice admits a response at this SHA-256 request.
  * Every allowed response reaches the paired wrapper entry with
      all 32 bytes readable in ordinary RAM.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (live)
open PushFixture (ram below)
open Spend (PushSequence)
open EngineWitness (Segment separate)
open EngineWitness.KeyHash (ShaReturned AfterSha RipemdAt ripemdCodeIn verifierMemory
  verifierInstalled shaReply)

set_option maxRecDepth 65536

variable {m : Memory} {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {s t u : State} {tx : Tx} {input : TxIn} {coins : List Coin} {coin : Coin} {back a : State}
  {scratch : Memory}

/-- The copied result and the original installed images give the
client's wrapper state, including the live stack guard. -/
theorem Copied.client (path : Copied key u back t) (prev : AfterSha m sig signature key u back)
    (ok : Segment.Installed m
      (EngineWitness.DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    RipemdAt m sig signature key u back t := by
  have call := path.call
  have data := prev.2.1.afterStack (by decide) (by decide) call.effect
  refine ⟨prev, call, data, (ripemdCodeIn ok).after data.kept, ?_⟩
  rw [call.thread]
  exact (data.kept _ _ (EngineWitness.low (by decide))
    (separate (by decide) (by decide) (by decide))).trans (EngineWitness.DigestLayout.guardIn ok)

/-- The paired SHA-256 request admits a concrete response for each
assignment of callee scratch. -/
theorem ShaSelected.serve (path : ShaSelected tx coins i input coin h signature key u)
    (heap : Memory) : ∃ back, shaReply heap u = some back ∧ ShaReturned u back := by
  obtain ⟨_, _, _, _, request, _⟩ := path
  exact request.serve heap

/-- The selected transaction reaches the RIPEMD-160 wrapper through
the paired request, its response and the paired 32-byte copy. -/
def RipemdSelected (tx : Tx) (coins : List Coin) (i : Nat) (input : TxIn) (coin : Coin)
    (h : List UInt8) (signature key : Script.Token) (u back t : State) : Prop :=
  let sig := input.scriptSig.code.val
  let initial := verifierMemory tx.body i input sig h
  ShaSelected tx coins i input coin h signature key u ∧ ShaReturned u back ∧
    Copied key u back t ∧ RipemdAt initial sig signature key u back t ∧
    Span ram.readable (t.regs 10) 32

/-- Every response allowed at the reached SHA-256 request supplies
the wrapper with the exact digest of the second unlocking push. -/
theorem ShaSelected.respond (path : ShaSelected tx coins i input coin h signature key u)
    (bounds : Spend.TxLimits tx.body)
    (unlock : PushSequence input.scriptSig.code.val [signature, key]) (size : h.length = 20)
    (answer : ShaReturned u back) :
    ∃ t, RipemdSelected tx coins i input coin h signature key u back t := by
  obtain ⟨_, ⟨_, _, start, _⟩, _, sha, _⟩ := id path
  have valid := (List.getElem?_eq_some_iff.mp start.inputAt).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  obtain ⟨installed, _⟩ := verifierInstalled valid fit unlock size input
  have prev := sha.finish answer
  obtain ⟨t, copy⟩ := copySha prev
  refine ⟨t, path, answer, copy, copy.client prev installed, ?_⟩
  rw [copy.call.ptr, copy.call.stack]
  exact below (by decide)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Copied.client
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ShaSelected.serve
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ShaSelected.respond

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
