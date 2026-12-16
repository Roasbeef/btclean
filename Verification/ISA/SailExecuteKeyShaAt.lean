import SailExecuteKeyShaWrite

/-!
  # The selected input at the RIPEMD-160 Write request

  The paired wrapper is also an ordinary checked caller. Its
  original stack and installed images give all the access facts
  for the existing method contract.

  Checked claims:
  * The second unlocking push supplies the complete 32-byte digest
    seen by the fresh receiver.
  * The request retains the original key, saved links and images.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (old live)
open PushFixture (ram ordinary below)
open EngineWitness (separate)
open EngineWitness.KeyHash (RipemdAt verifierMemory)
open EngineWitness.KeyHash (methodBase WriteAt WriteRequest)

set_option maxRecDepth 65536

variable {m : Memory} {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {t u w : State} {tx : Tx} {input : TxIn} {coins : List Coin} {coin : Coin} {back a : State}

/-- The paired Write call preserves all caller data needed by
the original checked method contract. -/
theorem Writing.client (reached : Writing key t w) (run : RipemdAt m sig signature key u back t) :
    WriteAt m sig signature key u back t w := by
  have call := reached.call
  obtain ⟨_, start, data, code, guard⟩ := id run
  have held := data.afterStack (by decide) (by decide) call.effect
  have kept : Core.Heap.Preserved live old 296 t.mem w.mem :=
    fun _ _ h gap => call.effect _ _ (EngineWitness.outside (by decide) (by decide) h gap)
  have same (a : Word) (lo : methodBase.toNat + 208 ≤ a.toNat) (hi : a.toNat + 8 ≤ 2^64) :=
    call.effect _ _ (separate (by decide) hi (.inl lo))
  refine ⟨run, call, held, code.after kept, ?_,
    (same _ (by decide) (by decide)).trans start.spill,
    (same _ (by decide) (by decide)).trans start.result⟩
  rw [start.thread] at guard
  rw [call.thread]
  exact (call.effect _ _ (separate (by decide) (by decide) (by decide))).trans guard


/-- A complete paired path reaches the checked Write call. Its input
and receiver both occupy ordinary RAM. -/
def WriteSelected (tx : Tx) (coins : List Coin) (i : Nat) (input : TxIn) (coin : Coin)
    (h : List UInt8) (signature key : Script.Token) (u back t w : State) : Prop :=
  let sig := input.scriptSig.code.val
  let initial := verifierMemory tx.body i input sig h
  RipemdSelected tx coins i input coin h signature key u back t ∧ Writing key t w ∧
    WriteAt initial sig signature key u back t w ∧ WriteRequest w ∧
    Span ram.readable (w.regs 11) 32 ∧ Span ram.readable (w.regs 10) 104 ∧
    Span ram.writable (w.regs 10) 104

/-- From every paired RIPEMD-160 wrapper entry, the same caller
initializes the receiver and transfers to the linked Write method. -/
theorem RipemdSelected.write
    (path : RipemdSelected tx coins i input coin h signature key u back t) :
    ∃ w, WriteSelected tx coins i input coin h signature key u back t w := by
  have run := path.2.2.2.1
  obtain ⟨w, reached⟩ := toWrite run
  have checked := reached.client run
  refine ⟨w, path, reached, checked, checked.request, ?_, ?_, ?_⟩
  · rw [reached.call.src]
    exact below (by decide)
  · rw [reached.call.ctx]
    exact below (by decide)
  rw [reached.call.ctx]
  exact EngineWitness.writable (by decide) (by decide)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Writing.client
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.RipemdSelected.write

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
