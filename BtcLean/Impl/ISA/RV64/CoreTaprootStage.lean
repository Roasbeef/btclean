import BtcLean.Impl.ISA.RV64.CoreProgramExit
import BtcLean.Impl.ISA.RV64.CoreTaprootCommitCode
import BtcLean.Impl.ISA.RV64.CoreTaprootMarked

/-!
  # The state between the calls of Core's commitment check on RV64

  Checked claims:
  * The calls change only the stack below the frame and a few slots of the
    frame. The status word, the marks of the annex and its hash stay.
  * The frame state of the start therefore holds at each point.
  * A stored range survives every change of other slots.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open CoreEval (Regs)
open CoreScriptHash (VerifySite)
open CoreSpend hiding Linked
open CoreWitness
open ShaReply (argument)
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The slots that the commitment check may change. -/
def commitSlots : List (Word × Nat) :=
  [(18446744073709502272#64, 49344), (16#64, 32), (88#64, 64), (248#64, 96), (553#64, 32)]

/-- The state between two calls. `script` and `control` are the headers of
the last two items, and `first` is the memory before the check. -/
structure Stage (C : ProgramCall) (vec src : Word) (c : Nat) (script control pc : Word)
    (first : Memory) (u : State) : Prop where
  /-- The registers. -/
  site : VerifySite (C.committing vec src c script control) pc u
  /-- The changes since the start. -/
  keep : Changes (spots C.sp commitSlots) first u.mem

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap first : Memory} {vec src script control pc back sp o : Word} {C : ProgramCall}
  {mine os : List (Word × Nat)} {k n c : Nat} {u v : State}

/-- The changed slots lie in the stack block of the function. -/
theorem commit_fit : programShape.Fits commitSlots := by decide

/-- The variables of the marks lie in the frame. -/
theorem marked_fit : programShape.Fits (cellSlots (markedCells C)) := by
  simp only [markedCells, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append]
  decide

/-- The frame state holds after changes to those slots. -/
theorem commitFrame (world : ProgramSetting p H lib S base start C)
    (before : FrameState H S base start programShape C.sp C.rest mine k m (markedCells C) [])
    (keep : Changes (spots C.sp commitSlots) m heap) :
    FrameState H S base start programShape C.sp C.rest mine k heap (markedCells C) [] :=
  before.store (rs := []) (os := commitSlots) world.fixed keep (by simp) commit_fit (by
    simp only [commitSlots, markedCells, ProgramCall.cells, cellSlots, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append]
    decide) marked_fit

/-- A range apart from the changed slots is clear of them. -/
theorem slotClear (gap : ∀ q ∈ os, SlotsApart q (o, n)) : Clear (spots sp os) (sp + o) n := by
  refine Clear.apart (r := (sp + o, n)) fun r mem => ?_
  obtain ⟨q, own, rfl⟩ := List.mem_map.mp mem
  exact (gap q own).spots (s := (o, n))

/-- A string in another slot stays. -/
theorem slotString (keep : Changes (spots sp os) m heap)
    (gap : ∀ q ∈ os, SlotsApart q (o, 32)) :
    argument heap (sp + o) 32#64 = argument m (sp + o) 32#64 :=
  keep.argument (slotClear gap)

/-- A word in another slot stays. -/
theorem slotWord (keep : Changes (spots sp os) m heap)
    (gap : ∀ q ∈ os, SlotsApart q (o, n)) : readLE heap (sp + o) n = readLE m (sp + o) n :=
  keep.read (slotClear gap)

/-- Two changes of slots in sequence. -/
theorem slotsAppend {qs : List (Word × Nat)} {out : Memory}
    (one : Changes (spots sp os) m heap) (two : Changes (spots sp qs) heap out) :
    Changes (spots sp (os ++ qs)) m out :=
  (StackBlock.spots_mono one fun _ mem => List.mem_append_left _ mem).trans
    (StackBlock.spots_mono two fun _ mem => List.mem_append_right _ mem)

/-- The next point after a call from `u`. -/
theorem Stage.after (regs : Regs (C.committing vec src c script control) u.regs)
    (now : Changes (spots C.sp commitSlots) first u.mem) (pc : v.pc = back)
    (top : v.regs 2 = u.regs 2) (kept : ∀ j ∈ CoreSha.saved, v.regs j = u.regs j)
    (keep : Changes (spots C.sp os) u.mem v.mem)
    (inside : ∀ q ∈ os, ∃ r ∈ commitSlots, (q.1 - r.1).toNat + q.2 ≤ r.2) :
    Stage C vec src c script control back first v :=
  ⟨⟨pc, fun q mem => by
    rcases committingOwn q mem with own | rfl
    · exact (kept _ own).trans (regs q mem)
    · exact top.trans (regs _ mem)⟩,
    now.trans (StackBlock.spots_cover keep inside)⟩

end BtcLean.Impl.ISA.RV64.CoreTaproot
