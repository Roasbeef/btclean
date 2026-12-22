import BtcLean.Impl.ISA.RV64.EngineWitnessDerObserved
import BtcLean.Impl.ISA.RV64.EngineWitnessEqualReject

/-!
  # The RV64 typed error from Step to Execute

  The dispatcher has preserved both error words and restored the saved
  controller slots. The remaining three returns forward the original box.

  Checked claims:
  * The actual CHECKSIG error reaches the linked Execute caller.
  * The original interface, object fields and protected input memory survive.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash
open TokenizerImages

set_option maxRecDepth 65536

variable {i count : Nat} {signature key : Script.Token} {method : UInt8}
  {m : Memory} {a s t u v z : State} {flags : Script.Flags}
  {fault : DerFailure} {d q r c p e y result final : State} {scratch temp : Memory}
  {sig h : List UInt8}

/-- Three checked returns restore the original Execute caller with
the public signature error and without changing any memory. -/
structure DerRejected (m : Memory) (fault : DerFailure) (result final : State) : Prop where
  /-- Step, executeLoop and Execute use the actual saved links. -/
  path : ∃ a b, Returns permissions result (· = a) ∧ a.pc = btcdRV64ExecuteLoopBase + 40 ∧
    Returns permissions a (· = b) ∧ b.pc = btcdRV64ExecuteBase + 60 ∧
    Returns permissions b (· = final)
  /-- The public caller receives a non-nil script error of the predicted kind. -/
  observed : DerObserved m fault final false
  /-- None of the last three returns writes memory. -/
  memory : final.mem = result.mem

/-- The original boxed error reaches the caller through the real return
paths, with no later allocation or other service response. -/
theorem DerHandler.reject (handler : DerHandler m fault a p y)
    (run : EqualReturns y result) (images : Images permissions live old m)
    (table : Btcd.RiscV.Text.Mapped btcdRV64ErrorITabBase btcdRV64ErrorITab m) :
    ∃ final, DerRejected m fault result final := by
  obtain ⟨_, pc, top, thread, mem, xt, xp, link, next, _, saved, _⟩ := run
  have fail := xt.trans handler.pair.1
  have ptr := xp.trans handler.pair.2
  have err := handler.fields
  have kept := handler.kept
  rw [← mem] at kept
  have method := images.method.after kept
  have loop := images.loop.after kept
  have wrapper := images.wrapper.after kept
  obtain ⟨p, a, first, ret, step, dest, sp, g, heap, tag, obj⟩ :=
    leaveStepError method.1 method.2.1 fail top (by simpa using link) (by decide)
      ⟨by decide, readable (by decide)⟩
  rw [← pc] at first
  obtain ⟨q, b, second, last, exit, entry, stack, tg, same, tab, data⟩ :=
    leaveLoopError (m := a.mem) (heap.symm ▸ loop.1) loop.2.1 tag sp (heap.symm ▸ next)
      (by decide) ⟨by decide, readable (by decide)⟩
  change a.pc = btcdRV64ExecuteLoopBase + 40 at dest
  rw [← dest] at second
  have stable := same.trans heap
  obtain ⟨r, final, wrapperPath, decoded, back, addr, rsp, tp, endMem, left, right⟩ :=
    leaveWrapper (m := b.mem) (stable.symm ▸ wrapper.1) wrapper.2.1 stack
      (stable.symm ▸ saved) (by decide) ⟨by decide, readable (by decide)⟩
  change b.pc = btcdRV64ExecuteBase + 60 at entry
  rw [← entry] at wrapperPath
  have returned := endMem.trans stable
  have errorTable := left.trans tab
  have reference := right.trans (data.trans obj)
  refine ⟨final, ⟨a, b, ⟨p, a, first, ret, step, rfl⟩, dest, ⟨q, b, second, last, exit, rfl⟩,
    entry, r, final, wrapperPath, decoded, back, rfl⟩, ⟨addr, rsp,
    tp.trans (tg.trans (g.trans thread)), ⟨errorTable, reference.trans ptr⟩,
    ?_, ?_, ?_, returned.symm ▸ kept⟩, returned⟩
  · rw [errorTable]; decide
  · rw [returned]
    exact kept.mapped (high (by decide) (by decide +kernel))
      (separate (by decide) (by decide +kernel) (by decide)) table
  rw [returned, reference, ptr, mem]
  exact err

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
