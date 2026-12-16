import SailExecuteKeyRipemdPlace

/-!
  # Preserving the selected caller from hash dispatch

  Carry the actual allocation and helper states from the paired
  hash dispatch. This fixes the original caller whose saved Step
  link the returning handler must restore.

  Checked claims:
  * The paired SHA-256 request retains the original selected
    transaction's protected stack fields and engine slots.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (old prior)
open Execute (hashBase)
open EngineWitness.KeyHash (verifierMemory HashKept)

set_option maxRecDepth 65536

variable {m : Memory} {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {t u w q : State} {tx : Tx} {input : TxIn} {coins : List Coin} {coin : Coin}

/-- The handler updates only its own frame and depth word before
the helper's SHA-256 call, relative to this exact dispatch. -/
theorem Invoked.kept (invoked : Invoked m i sig h signature key q w t)
    (sha : ShaInvoke sig signature key t u) : HashKept q.mem u.mem := by
  refine HashKept.trans (heap := t.mem) ?_ ?_
  · intro x n held gap depth
    have prior : Span (EngineWitness.prior 4) x n :=
      held.mono fun _ h => lt_of_lt_of_le h
        (by decide : (EngineWitness.window 2).toNat ≤ (EngineWitness.window 4).toNat)
    have frame : DisjointRead (hashBase old) 296 x n :=
      gap.storeField ((hashBase old).toNat - 0x7000) 296 (by decide)
    exact (invoked.call.keep prior (frame.storeField 240 8 (by decide))).trans
      (invoked.request.client.keep frame depth)
  rw [sha.call.memory]
  exact .stack (Execute.shaStores_framed _ _ _ _) (by decide) (by decide)

/-- This exact selected request carries its paired handler, allocation
and helper witnesses together with their combined memory frame. -/
theorem ShaSelected.origin (path : ShaSelected tx coins i input coin h signature key u) :
    let sig := input.scriptSig.code.val
    let m := verifierMemory tx.body i input sig h
    ∃ q w t, Selected tx coins i input coin h signature key q ∧
      Invoked m i sig h signature key q w t ∧ ShaInvoke sig signature key t u ∧
      HashKept q.mem u.mem := by
  obtain ⟨t, ⟨q, w, selected, invoked, _⟩, sha, _⟩ := path
  exact ⟨q, w, t, selected, invoked, sha, invoked.kept sha⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Invoked.kept
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ShaSelected.origin

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
