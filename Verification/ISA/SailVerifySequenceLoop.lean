import SailVerifySequenceCalls

/-!
  # The linked push loop as a path of client and service steps

  Read each payload into the current buffer or its replacement.
  A full stack grows through the linked helper. A spare slot takes
  the interpreter's allocation and transfer path. The returned states
  are those of the original checked run.

  Checked claims:
  * Every read and insertion is a checked path with explicit replies.
  * The initial insertion and any number of subsequent insertions
    connect the original interpreter entry to the reached state.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreSequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

open VerifySequencePool (permissions respond)
open Eval.Payload
open Core.StackItems (Items)

variable {s t : State} {sp buf ptr dest array old : Word}
  {cap n d count capacity : Nat} {live : Word → Prop}

/-- A checked path to the mapped delete entry ends with the
same concrete response used in the original trace. -/
theorem release {call : State} (trace : CheckedTrace permissions s call)
    (pc : call.pc = coreRV64SizedDeleteBase) (reply : respond call = some t) :
    Across s t :=
  (checked trace).tail (.inr ⟨reply, .inr (.inl pc)⟩)

private theorem read
    (run : Sequence.Read permissions live respond coreRV64EvalScriptBase sp
      buf cap dest n s t) : Across s t := by
  obtain ⟨_, path, _, readPath⟩ := run
  refine (checked path).trans ?_
  unfold SecondPath at readPath
  split at readPath
  · obtain ⟨_, _, _, tail, _, last⟩ := readPath
    exact checked (tail.tail last)
  obtain ⟨⟨_, ⟨_, _, alloc, free⟩, _, last⟩, _⟩ := readPath
  refine ((allocate alloc).trans ?_).tail (.inl last)
  unfold GetOp.ViaRelease at free
  split at free
  · exact checked free
  obtain ⟨_, _, go, pc, _, _, _, _, _, _, reply, _, _, back⟩ := free
  exact (release go pc reply).trans (checked back)

/-- Growing a full stack pairs both allocations, the source copy,
the relocation, the old array's release and the actual helper RET. -/
theorem fullCalls
    (calls : Full.Calls permissions live respond coreRV64EvalScriptBase 0x5300
      sp old array buf ptr d n s t) : Across s t := by
  obtain ⟨_, _, _, moved, free, path, _, last⟩ := calls
  obtain ⟨_, _, ⟨_, headers, payload⟩, copy, tail, _⟩ := moved
  obtain ⟨_, req, reply, _⟩ := free
  have allocated := (allocate headers).trans (allocate payload)
  have copied := (transfer copy).trans (checked tail)
  have released := release req.1 req.2.1 reply
  exact ((allocated.trans copied).trans released).trans (checked (path.tail last))

private theorem full
    (run : Full.Via permissions live respond coreRV64EvalScriptBase 0x5300
      old array buf ptr d n s t) : Across s t := by
  obtain ⟨_, _, entry, _, calls, more⟩ := run
  exact ((checked entry).trans (fullCalls calls)).trans (checked more)

/-- Placing a payload in an occupied stack follows the checked instructions
and explicit service replies of the selected growth or spare-slot path. -/
theorem place
    (run : Sequence.Place permissions live respond coreRV64EvalScriptBase 0x5300
      old array buf ptr d count capacity n s t) : Across s t := by
  obtain ⟨_, branch, tail⟩ := run
  refine Relation.ReflTransGen.trans ?_ (checked tail)
  split at branch
  · exact full branch.2
  obtain ⟨_, _, _, _, _, alloc, copy, done⟩ := branch
  exact ((allocate alloc).trans (spareCopy copy)).trans (checked done)

private theorem loop {x y : Sequence.Point}
    (path : Relation.ReflTransGen (Sequence.Edge permissions live respond
      coreRV64EvalScriptBase 0x5300 sp) x y) : Across x.state y.state := by
  induction path with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨_, _, _, _, load, _, push, _⟩ := step
    exact (ih.trans (read load)).trans (place push)

/-- All reached iterations connect the same interpreter entry and
loop endpoint, through the exact checked calls of both growth paths. -/
theorem reached {items : Items}
    (run : Sequence.Reached permissions live respond coreRV64EvalScriptBase 0x5300
      sp s items array count buf cap t) : Across s t := by
  obtain ⟨_, _, _, _, _, _, _, first, inserted, again, rest⟩ := run
  exact (((allocate first).trans (insertion inserted)).trans (checked again)).trans (loop rest)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreSequence.place
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreSequence.reached

end BtcLean.Impl.ISA.RV64.SailCheck.CoreSequence
