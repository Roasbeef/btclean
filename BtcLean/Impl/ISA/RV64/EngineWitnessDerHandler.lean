import BtcLean.Impl.ISA.RV64.EngineWitnessDerPreserved
import BtcLean.Impl.ISA.RV64.ExecuteDerLeave

/-!
  # Returning the typed script error to the RV64 dispatcher

  The positive response selects the real error epilogue. CHECKSIG sends
  the original interface to the dispatcher after filling the separate
  target. Both the dispatcher and its saved caller still use the same stack.

  Checked claims:
  * The two error words come from this execution's own handler frame.
  * Its saved dispatch slots and protected input bytes remain readable.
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

/-- The checked non-nil return restores the dispatcher with the same
object, link, original caller data and exact typed fields. -/
structure DerHandler (m : Memory) (fault : DerFailure) (a p y : State) : Prop where
  /-- The response runs through the linked epilogue's RET. -/
  path : Returns permissions p (· = y)
  /-- The dispatcher resumes at its own call site. -/
  pc : y.pc = btcdRV64DispatchOpcodeBase + 2760
  /-- The restored stack belongs to the original dispatcher. -/
  top : y.regs 2 = dispatchBase old
  /-- The current goroutine is unchanged. -/
  abi : y.regs 27 = 0x6000
  /-- The returned interface names the original conversion object. -/
  pair : y.regs 10 = btcdRV64ErrorITabBase ∧ y.regs 11 = window 5
  /-- The return performs no further writes. -/
  memory : y.mem = p.mem
  /-- All fields of the original object survive the classification. -/
  fields : ErrorAt y.mem (window 5) (word fault.code) fault.message.1 fault.message.2.2
  /-- All callers above the shared scratch retain their original data. -/
  higher : HashKept a.mem y.mem
  /-- The dispatcher can still read its own return link. -/
  outer : readLE y.mem (dispatchBase old) 8 = readLE a.mem (dispatchBase old) 8
  /-- The linked text and original arguments remain protected. -/
  kept : Core.Heap.Preserved live old 296 m y.mem

/-- For each private stack the checked early epilogue returns the original
typed error to dispatch, preserving the preceding controller state. -/
theorem DerAnswer.leave (answer : DerAnswer temp c p)
    (site : DerClassify fault v c) (fresh : FreshIssue scratch r v)
    (issue : DerIssue fault q r) (copied : DerCopied m fault signature a d q) :
    ∃ y, DerHandler m fault a p y := by
  have code := site.code.after answer.kept
  obtain ⟨tag, ptr, link⟩ := answer.reload site fresh issue copied
  obtain ⟨before, y, path, ret, step, pc, stack, g, mem, tab, obj⟩ :=
    leaveDerError code.handler.1 code.handler.2.1 (readable (by decide)) (by decide)
      answer.site.2.1 answer.site.2.2.2 link
  rw [← answer.site.1] at path
  refine ⟨y, ⟨before, y, path, ret, step, rfl⟩, pc, stack, g.trans answer.site.2.2.1,
    ⟨tab.trans tag, obj.trans ptr⟩, mem, mem.symm ▸ (answer.fields site).1,
    mem.symm ▸ answer.higher site fresh issue copied, ?_, ?_⟩
  · rw [mem]
    exact (answer.before site fresh (issueCaller (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans
      ((derIssueFrame issue.issue _ _ (separate (by decide) (by decide) (by decide))).trans
        copied.outer)
  have held := answer.kept
  rw [site.memory] at held
  rw [mem]
  exact ((copied.kept.trans issue.route.kept).trans
    (issueExternal fresh.caller.2.2.2)).trans held

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
