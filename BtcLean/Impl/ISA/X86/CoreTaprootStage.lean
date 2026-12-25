import BtcLean.Impl.ISA.X86.CoreTaprootLeave
import BtcLean.Impl.ISA.X86.CoreTaprootSite
import BtcLean.Impl.ISA.X86.FrameState

/-!
  # The state between the calls of Core's commitment check on x86-64

  Checked claims:
  * The calls change only the stack below the frame and a few slots of the
    frame. The status word, the marks of the annex and its hash stay.
  * The frame state of the start therefore holds at each point.
  * A stored range survives every change of other slots.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open ShaReply (argument)
open StackBlock (spots)
open Witness

set_option maxRecDepth 65536

/-- The slots that the commitment check may change. -/
def commitSlots : List (Word × Nat) :=
  [(18446744073709502280#64, 49336), (0#64, 32), (56#64, 8), (64#64, 32), (208#64, 96),
    (528#64, 33)]

/-- The state between two calls. `row` is the header of the control block and
`first` is the memory before the check. -/
structure Stage (C : ProgramCall) (fs vec src row pc : Word) (first : Memory) (u : State) :
    Prop where
  /-- The registers. -/
  site : Site C fs vec src pc u
  /-- The control block. -/
  last : u.regs 12 = row
  /-- The changes since the start. -/
  keep : Changes (spots C.sp commitSlots) first u.mem

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs vec src row pc back sp : Word} {C : ProgramCall}
  {mine os : List (Word × Nat)} {k n : Nat} {u v : State} {g : Nat → Word} {o : Word}

/-- The changed slots lie in the stack block of the function. -/
theorem commit_fit : programShape.Fits commitSlots := by decide

/-- The frame state holds after changes to those slots. -/
theorem commitFrame (world : ProgramSetting p H lib S base start fs C)
    (before : FrameState H S base start programShape C.sp C.rest mine k m (checkCells C) [])
    (keep : Changes (spots C.sp commitSlots) m heap) :
    FrameState H S base start programShape C.sp C.rest mine k heap (checkCells C) [] :=
  before.store (rs := []) (os := commitSlots) world.fixed keep (by simp) commit_fit (by
    simp only [commitSlots, checkCells, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
    decide) (by
    simp only [checkCells, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
    decide)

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

/-- The registers of the caller after a return. -/
theorem callBack {t : State} (call : Calling sp fs g m pc back t)
    (site : CallSite (t.regs 4 + 8) t.fsBase t.regs (readLE t.mem (t.regs 4) 8) v) :
    CallSite sp fs g back v := by
  rw [call.link, call.top, BitVec.sub_add_cancel, call.tls] at site
  exact ⟨site.pc, site.top, fun j mem => (site.kept j mem).trans (call.kept j mem), site.tls,
    site.direction⟩

/-- The next point after a call. -/
theorem Stage.after {here : Word} (h : Stage C fs vec src row here m u)
    (site : CallSite C.sp fs u.regs back v) (keep : Changes (spots C.sp os) u.mem v.mem)
    (inside : ∀ q ∈ os, ∃ r ∈ commitSlots, (q.1 - r.1).toNat + q.2 ≤ r.2) :
    Stage C fs vec src row back m v := by
  obtain ⟨pcV, topV, kept, tlsV, dfV⟩ := site
  rw [calleeSaved_all] at kept
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := kept
  exact ⟨⟨⟨pcV, tlsV, dfV, topV, k5.trans h.site.site.frame⟩, k13.trans h.site.status,
    k14.trans h.site.items, (congrArg (·.truncate 8) k15).trans h.site.bare,
    k3.trans h.site.witness⟩, k12.trans h.last,
    h.keep.trans (StackBlock.spots_cover keep inside)⟩

end BtcLean.Impl.ISA.X86.CoreTaproot
