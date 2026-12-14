import BtcLean.Impl.ISA.X86.VerifyResponderRegions

/-!
  # A finite SysV responder for Core's OP_1 execution

  Each request uses the actual stack pointer, pushed link and
  arguments at the pinned operator new or sized delete entry.
  A reply pops the link and returns the allocated pointer or zero.
  The service supplies a clear direction flag on every return,
  regardless of the incoming direction. The four requests depend
  only on the calling state.

  Checked claims:
  * The return clears DF without changing any other flag slot bit.
  * The number and stack helpers obtain their two fresh allocations.
  * The reached allocations determine the two pointers to release.
  * The responder satisfies PositiveHeap for the replay stack.
-/

namespace BtcLean.Impl.ISA.X86.VerifyWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open Eval.Numeric (ViaNew Both Allocations)

/-- Resume at the saved link, leaving the memory and FS base intact. -/
def resume (s : State) (ptr : Word) : State :=
  { s with
    pc := readLE s.mem (s.regs 4) 8
    regs := put (put (put s.regs dfSlot (s.regs dfSlot &&& ~~~1)) 4 (s.regs 4 + 8)) 0 ptr
    flags := .unknown }

/-- The two allocation sites have distinct links, stack addresses and
sizes. Their two releases must supply the matching pointers and sizes. -/
def respond (s : State) : Option State :=
  let link := readLE s.mem (s.regs 4) 8
  if s.pc = coreAMD64OperatorNewBase then
    if s.regs 4 = low ∧ link = coreAMD64ScriptNumBase + 262 ∧ s.regs 7 = 1 then
      some (resume s 0x5500)
    else if s.regs 4 = low + 32 ∧ link = coreAMD64StackMoveBase + 400 ∧ s.regs 7 = 24 then
      some (resume s 0x5600)
    else none
  else if s.pc = coreAMD64SizedDeleteBase ∧ s.regs 4 = sp + 1864 ∧
      ((link = coreAMD64VerifyScriptBase + 798 ∧ s.regs 7 = 0x5500 ∧ s.regs 6 = 1) ∨
       (link = coreAMD64VerifyScriptBase + 836 ∧ s.regs 7 = 0x5600 ∧ s.regs 6 = 24)) then
    some (resume s 0)
  else none

variable {s t : State} {buf fresh : Word}

/-- A synthetic SysV return clears the direction flag, without
relying on the incoming flag or any unspecified caller register. -/
theorem resume_direction (s : State) (ptr : Word) :
    (resume s ptr).directionFlag = false ∧
      (resume s ptr).regs dfSlot = (s.regs dfSlot &&& ~~~1) := by
  simp [State.directionFlag, resume, put, dfSlot]

/-- The return preserves both the live bytes and each integer
register required by the caller's ABI contract. -/
theorem resume_abi (keep : Word → Prop) (s : State) (ptr : Word) :
    GetOp.Resumes keep s (resume s ptr) := by
  refine ⟨rfl, rfl, rfl, ?_, fun _ _ => rfl⟩
  intro j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp only [resume, dfSlot, put_apply, ite_eq_right (by omega : j ≠ 48),
    ite_eq_right (by omega : j ≠ 0), ite_eq_right (by omega : j ≠ 4)]

private theorem resumed (keep : Word → Prop) (s : State) (ptr : Word) :
    GetOp.Resumes keep s (resume s ptr) := resume_abi keep s ptr

private theorem first (pc : s.pc = coreAMD64OperatorNewBase)
    (top : s.regs 4 = low) (link : readLE s.mem low 8 = coreAMD64ScriptNumBase + 262)
    (arg : s.regs 7 = 1) : respond s = some (resume s 0x5500) := by
  simp only [respond, pc, top, link, arg, and_self, ↓reduceIte]

private theorem second (pc : s.pc = coreAMD64OperatorNewBase)
    (top : s.regs 4 = low + 32)
    (link : readLE s.mem (low + 32) 8 = coreAMD64StackMoveBase + 400)
    (arg : s.regs 7 = 24) : respond s = some (resume s 0x5600) := by
  simp only [respond, pc, top, link, arg, and_self, ↓reduceIte]
  rfl

private theorem numberPtr (path : ViaNew permissions live respond coreAMD64OperatorNewBase
    (coreAMD64ScriptNumBase + 262) low 1 buf s t) : buf = 0x5500 := by
  obtain ⟨call, back, _, pc, _, _, top, link, arg, reply, _, ptr, _⟩ := path
  rw [first pc top link arg, Option.some.injEq] at reply
  subst back
  exact ptr.symm

/-- Every checked pair of allocator responses returns the two
reserved addresses, in order. -/
theorem pointers (path : Both permissions live respond (coreAMD64EvalScriptBase + 1094)
    low buf fresh s t) : buf = 0x5500 ∧ fresh = 0x5600 := by
  obtain ⟨_, one, call, back, _, pc, _, _, top, link, arg, reply, _, ptr, _⟩ := path
  rw [second pc top link arg, Option.some.injEq] at reply
  subst back
  exact ⟨numberPtr one, ptr.symm⟩

/-- The second response keeps the byte owned by the first, in addition
to the caller's live memory. -/
theorem allocations (s : State) :
    Allocations permissions live respond coreAMD64EvalScriptBase low s := by
  constructor
  · intro call _ pc _ _ top _ link arg
    exact ⟨_, first pc top link arg, resumed _ _ _, buffer⟩
  · intro buf mid run _ _ _ _ call _ pc _ _ top _ link arg
    rw [numberPtr run]
    exact ⟨_, second pc top link arg, resumed _ _ _, header⟩

/-- Sized delete accepts the two actual allocations at the verifier's
reached cleanup calls and preserves every live byte. -/
theorem releases (s : State) :
    Verify.ReleasePair permissions live live respond coreAMD64VerifyScriptBase
      coreAMD64EvalScriptBase sp low s := by
  intro buf fresh start run _ _ _
  obtain ⟨rfl, rfl⟩ := pointers run
  constructor
  · intro call req
    obtain ⟨pc, _, top, link, ptr, size, _⟩ := req.2.1
    refine ⟨_, ?_, resumed _ call 0⟩
    simp only [respond, pc, top, ptr, size]
    erw [link]
    rfl
  · intro mid _ _ call req
    obtain ⟨pc, _, top, link, ptr, size, _⟩ := req.2.1
    refine ⟨_, ?_, resumed _ call 0⟩
    simp only [respond, pc, top, ptr, size]
    erw [link]
    rfl

/-- The four replies satisfy the entry contract for any control path
that reaches this interpreter call at load bias zero. -/
theorem heap (fs : Word) (r : Nat → Word) (f : Flags) (m : Memory) :
    Verify.PositiveHeap permissions live live respond 0 sp low fs r f m :=
  fun s _ _ => ⟨allocations s, releases s⟩

end BtcLean.Impl.ISA.X86.VerifyWitness
