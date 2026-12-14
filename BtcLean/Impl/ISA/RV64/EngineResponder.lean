import BtcLean.Impl.ISA.RV64.ExecutePositiveCondition

/-!
  # A finite RV64 runtime for the OP_1 entry witness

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

namespace BtcLean.Impl.ISA.RV64.EngineWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Tokenizer (word errorType)

set_option maxRecDepth 16384

/-- NewEngine uses a 200-byte frame below the incoming SP of 0x8000. -/
def old : Word := 0x7f38

/-- Each allocation has a separate 64 KiB window. -/
def window (i : Nat) : Word := word (0x4000000 + 0x10000 * i)

/-- A conversion always has room outside the caller's frame. For the
concrete DropN stack, the result occupies window five. -/
def destination (sp : Word) : Word :=
  if sp.toNat < 0x4048000 ∨ 0x4050018 ≤ sp.toNat then window 5 else window 6

/-- Copy the supplied error byte for byte, regardless of its contents. -/
def copyError (m : Memory) (src dst : Word) : Memory :=
  fun x => if (x - dst).toNat < 24 then m (src + (x - dst)) else m x

/-- The response restores the caller link, SP and goroutine, puts the
result in x10 and poisons the remaining caller-saved registers. -/
def resume (s : State) (ptr : Word) (m : Memory) : State :=
  let regs := fun j => match j with
    | 0 => 0
    | 2 | 3 | 4 | 27 => s.regs j
    | 10 => ptr
    | _ => 0xdead
  ⟨s.regs 1, regs, m⟩

/-- The request's actual link, type, length and capacity determine
the response. Allocation leaves the previously live bytes intact. -/
def respond (s : State) : Option State :=
  let alloc := fun i => some (resume s (window i) s.mem)
  if s.pc = btcdRV64NewObjectBase then
    if s.regs 1 = btcdRV64NewEngineBase + 226 ∧ s.regs 10 = btcdRV64EngineTypeBase then
      alloc 0
    else if s.regs 1 = btcdRV64NewEngineBase + 682 ∧ s.regs 10 = btcdRV64ScriptPairTypeBase then
      alloc 1
    else none
  else if s.pc = btcdRV64MakeSliceBase ∧ s.regs 11 = 0 then
    if s.regs 1 = btcdRV64NewEngineBase + 1096 ∧ s.regs 10 = btcdRV64ByteSliceTypeBase ∧
        s.regs 12 = 1003 then alloc 2
    else if s.regs 1 = btcdRV64NewEngineBase + 1160 ∧ s.regs 10 = btcdRV64ByteSliceTypeBase ∧
        s.regs 12 = 1000 then alloc 3
    else if s.regs 1 = btcdRV64PushIntBase + 74 ∧ s.regs 10 = btcdRV64ByteTypeBase ∧
        s.regs 12 = 9 then alloc 4
    else none
  else if s.pc = btcdRV64ConvTBase ∧ s.regs 10 = errorType btcdRV64ErrorITab then
    let dst := destination (s.regs 2)
    some (resume s dst (copyError s.mem (s.regs 11) dst))
  else none

variable {p : Permissions} {s t : State} {live : Word → Prop} {r : Nat → Word}
  {sp g vm pair main alt buf script len cap : Word} {m : Memory}

/-- A plain allocation preserves every byte and resumes at the caller link. -/
theorem resumes (live : Word → Prop) (s : State) (ptr : Word) :
    Next.Resumes live s (resume s ptr s.mem) :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

/-- The first typed newobject call selects the engine region. -/
theorem engineReply (h : ObjectCall p sp g (btcdRV64NewEngineBase + 226)
    btcdRV64EngineTypeBase btcdRV64EngineType 440 s) :
    respond s = some (resume s (window 0) s.mem) := by
  obtain ⟨pc, link, _, _, typ, _⟩ := h
  simp only [respond, pc, link, typ]
  rfl

/-- The second typed newobject call selects the pair of headers. -/
theorem pairReply (h : ObjectCall p sp g (btcdRV64NewEngineBase + 682)
    btcdRV64ScriptPairTypeBase btcdRV64ScriptPairType 48 s) :
    respond s = some (resume s (window 1) s.mem) := by
  obtain ⟨pc, link, _, _, typ, _⟩ := h
  simp only [respond, pc, link, typ]
  rfl

/-- The capacity-1003 makeslice request selects the main stack. -/
theorem mainReply (h : StackCall p sp g (btcdRV64NewEngineBase + 1096) 1003 s) :
    respond s = some (resume s (window 2) s.mem) := by
  obtain ⟨pc, link, _, _, typ, len, size, _⟩ := h
  simp only [respond, pc, link, typ, len, size]
  rfl

/-- The capacity-1000 makeslice request selects the alternate stack. -/
theorem altReply (h : StackCall p sp g (btcdRV64NewEngineBase + 1160) 1000 s) :
    respond s = some (resume s (window 3) s.mem) := by
  obtain ⟨pc, link, _, _, typ, len, size, _⟩ := h
  simp only [respond, pc, link, typ, len, size]
  rfl

/-- PushInt receives a separate nine-byte buffer. -/
theorem numberReply (h : NumberCall p sp g s) :
    respond s = some (resume s (window 4) s.mem) := by
  obtain ⟨pc, link, _, _, typ, len, size, _⟩ := h
  simp only [respond, pc, link, typ, len, size]
  rfl

/-- Every completed engine allocation has the same address. -/
theorem enginePtr (h : ViaObject p live respond sp g (btcdRV64NewEngineBase + 226)
    btcdRV64EngineTypeBase btcdRV64EngineType 440 vm s t) : vm = window 0 := by
  obtain ⟨a, b, _, call, answer, _, ptr, _⟩ := h
  rw [engineReply call] at answer
  cases answer
  exact ptr.symm

/-- The first two typed paths fix the engine and array locations. -/
theorem pairPtrs (h : ViaPair p live respond sp vm pair r m t) :
    vm = window 0 ∧ pair = window 1 := by
  obtain ⟨s, first, a, b, _, call, answer, _, ptr, _⟩ := h
  rw [pairReply call] at answer
  cases answer
  exact ⟨enginePtr first, ptr.symm⟩

/-- The first stack allocation always returns window two. -/
theorem mainPtr (h : ViaStack p live respond sp g (btcdRV64NewEngineBase + 1096)
    1003 main s t) : main = window 2 := by
  obtain ⟨a, b, _, call, answer, _, ptr, _⟩ := h
  rw [mainReply call] at answer
  cases answer
  exact ptr.symm

/-- A returned engine under this responder has four fixed allocation
addresses, independently of the intermediate checked traces. -/
theorem returnedPtrs (h : Returned p live respond sp vm pair main alt r m script len cap t) :
    vm = window 0 ∧ pair = window 1 ∧ main = window 2 ∧ alt = window 3 := by
  obtain ⟨_, ⟨u, v, first, second, a, b, _, call, answer, _, ptr, _⟩, _⟩ := h
  rw [altReply call] at answer
  cases answer
  exact ⟨(pairPtrs first).1, (pairPtrs first).2, mainPtr second, ptr.symm⟩

/-- Every reached number allocation returns window four. -/
theorem numberPtr (h : ViaNumber p live respond sp g buf s t) : buf = window 4 := by
  obtain ⟨a, b, _, call, answer, _, ptr, _⟩ := h
  rw [numberReply call] at answer
  cases answer
  exact ptr.symm

end BtcLean.Impl.ISA.RV64.EngineWitness
