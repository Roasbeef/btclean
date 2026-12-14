import BtcLean.Impl.ISA.X86.VerifySavedWitnessRegions

/-!
  # A finite response function for the x86-64 saved number

  Extend the OP_1 responder at the verifier's own call slot. Two
  additional operator new links allocate the saved vector and byte.
  Two additional delete links release them in reverse order.

  Checked claims:
  * The serializer and move requests use the original responder.
  * The copy requests get the two fresh, aligned heap slots.
  * Every release checks the actual link, pointer and size.
-/

namespace BtcLean.Impl.ISA.X86.VerifySavedWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (permissions live sp low resume)
open Eval.Numeric (ViaNew Both Allocations)

/-- Answer the four saved stack requests by their actual link,
pointer and size, leaving the original four requests unchanged. -/
def respond (s : State) : Option State :=
  let link := readLE s.mem (s.regs 4) 8
  if s.regs 4 = sp + 1864 then
    if s.pc = coreAMD64OperatorNewBase then
      if link = coreAMD64VerifyScriptBase + 1302 ∧ s.regs 7 = 24 then
        some (resume s 0x5700)
      else if link = coreAMD64VerifyScriptBase + 1342 ∧ s.regs 7 = 1 then
        some (resume s 0x5800)
      else none
    else if s.pc = coreAMD64SizedDeleteBase ∧
        ((link = coreAMD64VerifyScriptBase + 692 ∧ s.regs 7 = 0x5800 ∧ s.regs 6 = 1) ∨
         (link = coreAMD64VerifyScriptBase + 725 ∧ s.regs 7 = 0x5700 ∧ s.regs 6 = 24)) then
      some (resume s 0)
    else VerifyWitness.respond s
  else VerifyWitness.respond s

variable {s t : State} {buf src dst ptr : Word}

private theorem resumed (keep : Word → Prop) (s : State) (ptr : Word) :
    GetOp.Resumes keep s (resume s ptr) := by
  refine ⟨rfl, rfl, rfl, ?_, fun _ _ => rfl⟩
  intro j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp only [resume, put_apply, ite_eq_right (by omega : j ≠ 0), ite_eq_right (by omega : j ≠ 4)]

private theorem original {entry link stack size : Word} {outer : Word → Prop}
    (run : ViaNew permissions outer respond entry link stack size ptr s t)
    (away : stack ≠ sp + 1864) :
    ViaNew permissions outer VerifyWitness.respond entry link stack size ptr s t := by
  obtain ⟨call, back, path, pc, code, ex, top, ret, arg, reply, post⟩ := run
  simp only [respond, top, ite_eq_right away] at reply
  exact ⟨call, back, path, pc, code, ex, top, ret, arg, reply, post⟩

/-- The original allocations still return the first byte and header
at their two reserved slots. -/
theorem pointers (run : Both permissions live respond (coreAMD64EvalScriptBase + 1094)
    low buf src s t) : buf = 0x5500 ∧ src = 0x5600 := by
  obtain ⟨mid, first, second⟩ := run
  exact VerifyWitness.pointers ⟨mid, original first (by decide), original second (by decide)⟩

/-- The two original allocator sites still obtain their fresh storage. -/
theorem allocations (s : State) :
    Allocations permissions live respond coreAMD64EvalScriptBase low s := by
  have old := VerifyWitness.allocations s
  constructor
  · intro call run pc code ex top align ret arg
    simp only [respond, top, ite_eq_right (by decide : low ≠ sp + 1864)]
    exact old.1 call run pc code ex top align ret arg
  · intro buf mid run byte pc stack link call path site code ex top align ret arg
    simp only [respond, top, ite_eq_right (by decide : low + 32 ≠ sp + 1864)]
    exact old.2 buf mid (original run (by decide)) byte pc stack link
      call path site code ex top align ret arg

private theorem savedVector (pc : s.pc = coreAMD64OperatorNewBase)
    (top : s.regs 4 = sp + 1864)
    (link : readLE s.mem (sp + 1864#64) 8 = coreAMD64VerifyScriptBase + 1302)
    (arg : s.regs 7 = 24) : respond s = some (resume s 0x5700) := by
  simp only [respond, pc, top, arg, ↓reduceIte]
  erw [link]
  rfl

private theorem savedByte (pc : s.pc = coreAMD64OperatorNewBase)
    (top : s.regs 4 = sp + 1864)
    (link : readLE s.mem (sp + 1864#64) 8 = coreAMD64VerifyScriptBase + 1342)
    (arg : s.regs 7 = 1) : respond s = some (resume s 0x5800) := by
  simp only [respond, pc, top, arg, ↓reduceIte]
  erw [link]
  rfl

private theorem vectorPtr (path : Verify.ViaCopyVector permissions live respond
    coreAMD64VerifyScriptBase sp buf src dst s t) : dst = 0x5700 := by
  obtain ⟨⟨call, back, _, pc, _, _, top, link, arg, reply, _, result, _⟩, _⟩ := path
  rw [savedVector pc top link arg, Option.some.injEq] at reply
  subst back
  exact result.symm

/-- Both reached saved copy requests return their designated addresses. -/
theorem copied (path : Verify.ViaCopies permissions live respond coreAMD64VerifyScriptBase
    sp buf src dst ptr s t) : dst = 0x5700 ∧ ptr = 0x5800 := by
  obtain ⟨_, _, first, _, ⟨call, back, _, pc, _, _, top, link, arg, reply, _, result, _⟩, _⟩ := path
  rw [savedByte pc top link arg, Option.some.injEq] at reply
  subst back
  exact ⟨vectorPtr first, result.symm⟩

/-- After the original two allocations, the verifier's reached
24-byte and one-byte requests return separate fresh storage. -/
theorem copyHeap (m : Memory) : Verify.CopyHeap permissions live respond 0 sp low 0x6000
    regs .unknown m := by
  intro s t buf src _ run _ _
  obtain ⟨rfl, rfl⟩ := pointers run
  constructor
  · intro call _ req
    obtain ⟨pc, _, _, top, _, _, link, arg⟩ := req
    rw [top] at link
    exact ⟨_, savedVector pc top link arg, resumed _ _ _, vector⟩
  · intro dst call first req
    obtain ⟨pc, _, _, top, _, _, link, arg⟩ := req
    rw [top] at link
    rw [vectorPtr first]
    exact ⟨_, savedByte pc top link arg, resumed _ _ _, payload⟩

/-- The four matching deletes release the saved stack before the
original stack, freeing the payload first in each. Each delete resumes
at its checked link. -/
theorem deletes (m : Memory) : Verify.SavedDeletes permissions live live respond
    0 sp low 0x6000 regs .unknown m := by
  intro s t u y buf src dst ptr _ run copy _ _ start _ _
  obtain ⟨rfl, rfl⟩ := pointers run
  obtain ⟨rfl, rfl⟩ := copied copy
  refine ⟨⟨?_, fun _ _ _ => ?_⟩, fun _ _ _ _ _ _ _ => ⟨?_, fun _ _ _ => ?_⟩⟩
  all_goals
    intro call req
    obtain ⟨pc, _, top, link, ptr, size, _⟩ := req.2.1
    refine ⟨_, ?_, resumed _ call 0⟩
    simp only [respond, VerifyWitness.respond, pc, top, ptr, size]
    erw [link]
    rfl

end BtcLean.Impl.ISA.X86.VerifySavedWitness
