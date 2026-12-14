import BtcLean.Impl.ISA.X86.ExecutePositiveCondition
import BtcLean.Impl.ISA.RV64.EngineResponder

/-!
  # A finite AMD64 runtime for the OP_1 entry witness

  The stack and heap addresses match Verification/ISA/EngineCheck.
  The call site identifies the allocation, so the response function
  needs no execution trace or mutable counter. It returns separate
  regions for the engine, array, two stacks and the encoded number.
  The conversion copies exactly the 24 bytes supplied by its caller.

  Checked claims:
  * Each of the five typed requests selects its designated address.
  * A constructor path under this responder fixes all four object
    addresses. The selected number buffer is fixed as well.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.EngineWitness (window destination copyError)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Tokenizer (word errorType)

set_option maxRecDepth 16384

/-- The response pops the stacked link, preserves RBP, g, XMM15 and
FS, returns the pointer in RAX and poisons the other registers. -/
def resume (s : State) (ptr : Word) (m : Memory) : State :=
  let regs := fun j => match j with
    | 0 => ptr
    | 4 => s.regs 4 + 8
    | 5 | 14 | 46 | 47 => s.regs j
    | _ => 0xdead
  ⟨readLE s.mem (s.regs 4) 8, regs, .unknown, m, s.fsBase⟩

/-- The request's actual link, type, length and capacity determine
the response. Allocation leaves the previously live bytes intact. -/
def respond (s : State) : Option State :=
  let link := readLE s.mem (s.regs 4) 8
  let alloc := fun i => some (resume s (window i) s.mem)
  if s.pc = btcdAMD64NewObjectBase then
    if link = btcdAMD64NewEngineBase + 261 ∧ s.regs 0 = btcdAMD64EngineTypeBase then
      alloc 0
    else if link = btcdAMD64NewEngineBase + 824 ∧ s.regs 0 = btcdAMD64ScriptPairTypeBase then
      alloc 1
    else none
  else if s.pc = btcdAMD64MakeSliceBase ∧ s.regs 3 = 0 then
    if link = btcdAMD64NewEngineBase + 1447 ∧ s.regs 0 = btcdAMD64ByteSliceTypeBase ∧
        s.regs 1 = 1003 then alloc 2
    else if link = btcdAMD64NewEngineBase + 1531 ∧ s.regs 0 = btcdAMD64ByteSliceTypeBase ∧
        s.regs 1 = 1000 then alloc 3
    else if link = btcdAMD64PushIntBase + 55 ∧ s.regs 0 = btcdAMD64ByteTypeBase ∧
        s.regs 1 = 9 then alloc 4
    else none
  else if s.pc = btcdAMD64ConvTBase ∧ s.regs 0 = errorType btcdAMD64ErrorITab then
    let dst := destination (s.regs 4)
    some (resume s dst (copyError s.mem (s.regs 3) dst))
  else none

variable {p : Permissions} {s t : State} {live : Word → Prop} {r : Nat → Word}
  {sp fs g vm pair main alt buf script len cap : Word} {f : Flags} {m : Memory}

/-- A plain allocation preserves every byte and resumes at the caller link. -/
theorem resumes (live : Word → Prop) (s : State) (ptr : Word) :
    Next.Resumes live s (resume s ptr s.mem) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

/-- The first typed newobject call selects the engine region. -/
theorem engineReply (h : ObjectCall p sp g fs (btcdAMD64NewEngineBase + 261)
    btcdAMD64EngineTypeBase btcdAMD64EngineType 440 s) :
    respond s = some (resume s (window 0) s.mem) := by
  obtain ⟨pc, top, _, _, _, _, _, _, link, typ, _⟩ := h
  simp only [respond, pc, top, link, typ]
  rfl

/-- The second typed newobject call selects the pair of headers. -/
theorem pairReply (h : ObjectCall p sp g fs (btcdAMD64NewEngineBase + 824)
    btcdAMD64ScriptPairTypeBase btcdAMD64ScriptPairType 48 s) :
    respond s = some (resume s (window 1) s.mem) := by
  obtain ⟨pc, top, _, _, _, _, _, _, link, typ, _⟩ := h
  simp only [respond, pc, top, link, typ]
  rfl

/-- The capacity-1003 makeslice request selects the main stack. -/
theorem mainReply (h : StackCall p sp g fs (btcdAMD64NewEngineBase + 1447) 1003 s) :
    respond s = some (resume s (window 2) s.mem) := by
  obtain ⟨pc, top, _, _, _, _, _, _, link, typ, len, size, _⟩ := h
  simp only [respond, pc, top, link, typ, len, size]
  rfl

/-- The capacity-1000 makeslice request selects the alternate stack. -/
theorem altReply (h : StackCall p sp g fs (btcdAMD64NewEngineBase + 1531) 1000 s) :
    respond s = some (resume s (window 3) s.mem) := by
  obtain ⟨pc, top, _, _, _, _, _, _, link, typ, len, size, _⟩ := h
  simp only [respond, pc, top, link, typ, len, size]
  rfl

/-- PushInt receives a separate nine-byte buffer. -/
theorem numberReply (h : NumberCall p sp fs g s) :
    respond s = some (resume s (window 4) s.mem) := by
  obtain ⟨pc, top, _, _, _, _, _, _, link, typ, len, size, _⟩ := h
  simp only [respond, pc, top, link, typ, len, size]
  rfl

/-- Every completed engine allocation has the same address. -/
theorem enginePtr (h : ViaObject p live respond sp g fs (btcdAMD64NewEngineBase + 261)
    btcdAMD64EngineTypeBase btcdAMD64EngineType 440 vm s t) : vm = window 0 := by
  obtain ⟨a, b, _, call, answer, _, ptr, _⟩ := h
  rw [engineReply call] at answer
  cases answer
  exact ptr.symm

/-- The first two typed paths fix the engine and array locations. -/
theorem pairPtrs (h : ViaPair p live respond sp fs vm pair r f m t) :
    vm = window 0 ∧ pair = window 1 := by
  obtain ⟨s, first, a, b, _, call, answer, _, ptr, _⟩ := h
  rw [pairReply call] at answer
  cases answer
  exact ⟨enginePtr first, ptr.symm⟩

/-- The first stack allocation always returns window two. -/
theorem mainPtr (h : ViaStack p live respond sp g fs (btcdAMD64NewEngineBase + 1447)
    1003 main s t) : main = window 2 := by
  obtain ⟨a, b, _, call, answer, _, ptr, _⟩ := h
  rw [mainReply call] at answer
  cases answer
  exact ptr.symm

/-- A returned engine under this responder has four fixed allocation
addresses, independently of the intermediate checked traces. -/
theorem returnedPtrs (h : Returned p live respond sp fs vm pair main alt r f m script len cap t) :
    vm = window 0 ∧ pair = window 1 ∧ main = window 2 ∧ alt = window 3 := by
  obtain ⟨_, ⟨u, v, first, second, a, b, _, call, answer, _, ptr, _⟩, _⟩ := h
  rw [altReply call] at answer
  cases answer
  exact ⟨(pairPtrs first).1, (pairPtrs first).2, mainPtr second, ptr.symm⟩

/-- Every reached number allocation returns window four. -/
theorem numberPtr (h : ViaNumber p live respond sp fs g buf s t) : buf = window 4 := by
  obtain ⟨a, b, _, call, answer, _, ptr, _⟩ := h
  rw [numberReply call] at answer
  cases answer
  exact ptr.symm

end BtcLean.Impl.ISA.X86.EngineWitness
