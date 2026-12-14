import BtcLean.Impl.ISA.RV64.VerifyPositiveSpend
import BtcLean.Impl.ISA.RV64.EngineWitnessSegment

/-!
  # A Core RV64 runtime for the inline OP_1 fixture

  Use the external calls from CoreSpendCheck with the direct operator
  new response and no delete spills. Each call uses the register state
  at the reached PC. The allocator distinguishes the serializer's byte
  and the stack vector by their requested sizes and return links.

  Checked claims:
  * The runtime clears exactly the requested 32 bytes on a valid fill.
  * The two allocation results are fresh and the checked calls fix their
    addresses uniquely. The second allocation protects the first byte.
  * The runtime accepts matching sized deletes in the verifier.
-/

namespace BtcLean.Impl.ISA.RV64.VerifyWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.EngineWitness (interval separate)
open BtcLean.Impl.ISA.RV64.Verify
open Eval.Numeric (serializerLive owned ViaNew Both Allocations)

set_option maxRecDepth 16384

/-- The 720-byte verifier frame starts below the incoming SP. -/
def sp : Word := 0x8000 - 720

/-- The serializer uses 144 bytes below EvalScript. -/
def low : Word := child sp - 144

/-- The loader resolves the memset slot to this external entry. -/
def fill : Word := 0x5400

/-- The runtime protects all caller bytes outside its heap area. -/
def live (x : Word) : Prop := x.toNat < 0x5500 ∨ 0x6000 ≤ x.toNat

/-- The entire fixture is readable. Stores target the status word,
two allocation regions or stack. The linked text is read-only. -/
def permissions : Permissions where
  executable x := 0x60000 ≤ x.toNat ∧ x.toNat < 0x900000
  readable x := x.toNat < 0xe00000
  writable x := (0x4000 ≤ x.toNat ∧ x.toNat < 0x4004) ∨
    (0x5500 ≤ x.toNat ∧ x.toNat < 0x6000) ∨ (0x7000 ≤ x.toNat ∧ x.toNat < 0x8000)
  protectedCode := by intro x text write; omega

/-- A successful allocation returns the pointer in a0 and resumes
at the incoming link, preserving memory and every other register. -/
def allocate (s : State) (ptr : Word) : State :=
  ⟨s.regs 1, put s.regs 10 ptr, s.mem⟩

/-- Provide only a bounded memset, two specified allocations and
the matching sized deletes. The response uses no verdict input. -/
def respond (s : State) : Option State :=
  if s.pc = fill ∧ s.regs 11 = 0 ∧ s.regs 12 = 32 then
    some ⟨s.regs 1, s.regs, storeLE 32 s.mem (s.regs 10) 0⟩
  else if s.pc = coreRV64OperatorNewBase then
    if s.regs 1 = coreRV64ScriptNumBase + 192 ∧ s.regs 2 = low ∧ s.regs 10 = 1 then
      some (allocate s 0x5500)
    else if s.regs 1 = coreRV64StackMoveBase + 314 ∧ s.regs 2 = low + 32 ∧ s.regs 10 = 24 then
      some (allocate s 0x5600)
    else none
  else if s.pc = coreRV64SizedDeleteBase ∧ s.regs 2 = sp ∧
      ((s.regs 1 = coreRV64VerifyScriptBase + 448 ∧ s.regs 10 = 0x5500 ∧ s.regs 11 = 1) ∨
       (s.regs 1 = coreRV64VerifyScriptBase + 472 ∧ s.regs 10 = 0x5600 ∧ s.regs 11 = 24)) then
    some ⟨s.regs 1, s.regs, s.mem⟩
  else none

/-- Every resolved zero-fill request gets the specified 32-byte store. -/
theorem fills : Memset.Runtime permissions fill respond := by
  intro s req
  obtain ⟨pc, _, _, zero, size, _⟩ := req
  refine ⟨⟨s.regs 1, s.regs, storeLE 32 s.mem (s.regs 10) 0⟩, ?_, rfl, rfl,
    fun _ _ => rfl, fun _ _ _ => rfl⟩
  rw [respond, ite_eq_left ⟨pc, zero, size⟩]

variable {a buf fresh : Word} {n : Nat} {s t : State}

/-- Every address below the fixture limit is readable. -/
theorem readable (fit : a.toNat + n ≤ 0xe00000) : Span permissions.readable a n :=
  interval (by omega) fun _ _ hi => hi.trans_le fit

/-- The stack interval is writable. -/
theorem writable (lo : 0x7000 ≤ a.toNat) (hi : a.toNat + n ≤ 0x8000) :
    Span permissions.writable a n :=
  interval (by omega) fun _ start stop => .inr (.inr ⟨lo.trans start, stop.trans_le hi⟩)

private theorem resumes (keep : Word → Prop) (s : State) (ptr : Word) :
    GetOp.Resumes keep s (allocate s ptr) := by
  refine ⟨rfl, ?_, fun _ _ => rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp [allocate, put, show j ≠ 10 by omega]

/-- The serializer's single byte is separate from all prior live data. -/
theorem payload : Number.Allocation (serializerLive live low) permissions 0x5500 := by
  refine ⟨⟨by decide, readable (by decide), interval (by decide) ?_⟩,
    interval (by decide) ?_, by decide, by decide, fun _ hi => by omega⟩
  · intro x lo hi
    have eq : x = 0x5500 := BitVec.eq_of_toNat_eq (by omega)
    subst x
    unfold serializerLive live
    decide
  · intro x lo hi
    exact .inr (.inl ⟨lo, hi.trans_le (by decide)⟩)

/-- The stack allocation misses the payload as well as the original live bytes. -/
theorem vector : StackMove.Allocation (owned live 0x5500) permissions 0x5600 := by
  refine ⟨⟨by decide, readable (by decide), interval (by decide) ?_⟩,
    interval (by decide) ?_, by decide, by decide, fun _ hi => by omega⟩
  · intro x lo hi
    unfold owned live
    have start : 0x5600 ≤ x.toNat := lo
    have stop : x.toNat < 0x5618 := hi
    rintro (h | rfl)
    · omega
    · exact (by decide : ¬0x5600 ≤ (0x5500 : Word).toNat) start
  · intro x lo hi
    exact .inr (.inl ⟨le_trans (by decide) lo, hi.trans_le (by decide)⟩)

private theorem numberReply (pc : s.pc = coreRV64OperatorNewBase)
    (link : s.regs 1 = coreRV64ScriptNumBase + 192) (top : s.regs 2 = low)
    (size : s.regs 10 = 1) : respond s = some (allocate s 0x5500) := by
  rw [respond, pc, link, top, size]
  rfl

private theorem moveReply (pc : s.pc = coreRV64OperatorNewBase)
    (link : s.regs 1 = coreRV64StackMoveBase + 314) (top : s.regs 2 = low + 32)
    (size : s.regs 10 = 24) : respond s = some (allocate s 0x5600) := by
  rw [respond, pc, link, top, size]
  rfl

/-- The actual allocation from the serializer returns the first address. -/
theorem payloadPtr (path : ViaNew permissions live respond
    (coreRV64EvalScriptBase + 1318 + 0x20f198) (coreRV64EvalScriptBase + 1318 + -0x732 + 192)
    low 1 buf s t) : buf = 0x5500 := by
  obtain ⟨call, back, _, pc, _, _, top, link, size, reply, _, result, _⟩ := path
  rw [numberReply pc link top size] at reply
  cases reply
  exact result.symm

/-- The allocator admits both reached requests and protects the
previously allocated payload during vector insertion. -/
theorem allocations (s : State) :
    Allocations permissions live respond coreRV64EvalScriptBase low s := by
  constructor
  · intro call _ pc _ _ top _ link size
    exact ⟨_, numberReply pc link top size, resumes _ _ _, payload⟩
  intro buf t path _ _ _ _ _ _ call _ pc _ _ top _ link size
  rw [payloadPtr path]
  exact ⟨_, moveReply pc link top size, resumes _ _ _, vector⟩

/-- The two checked allocation calls force the exact payload and vector addresses. -/
theorem pointers (path : Both permissions live respond (coreRV64EvalScriptBase + 1318)
    low buf fresh s t) : buf = 0x5500 ∧ fresh = 0x5600 := by
  obtain ⟨mid, number, call, back, _, pc, _, _, top, link, size, reply, _, result, _⟩ := path
  rw [moveReply pc link top size] at reply
  cases reply
  exact ⟨payloadPtr number, result.symm⟩

/-- Both reached sized deletes match the allocations and preserve the caller. -/
theorem releases (s : State) : ReleasePair permissions live live respond
    coreRV64VerifyScriptBase coreRV64EvalScriptBase sp low s := by
  intro buf fresh start path _ _ _
  obtain ⟨rfl, rfl⟩ := pointers path
  constructor
  · intro call req
    obtain ⟨_, ⟨pc, link, ptr, size, _⟩, _, _, top, _⟩ := req
    refine ⟨⟨call.regs 1, call.regs, call.mem⟩, ?_, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    rw [respond, pc, link, top, ptr, size]
    rfl
  intro mid _ _ call req
  obtain ⟨_, ⟨pc, link, ptr, size, _⟩, _, _, top, _⟩ := req
  refine ⟨⟨call.regs 1, call.regs, call.mem⟩, ?_, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  rw [respond, pc, link, top, ptr, size]
  rfl

/-- The two heap calls and their releases are available at the reached
locking-script entry, independently of the verdict or status. -/
theorem heap (r : Nat → Word) (m : Memory) (guard : Word) :
    PositiveHeap permissions live live fill respond 0 sp low guard r m :=
  fun s _ _ => ⟨allocations s, releases s⟩

end BtcLean.Impl.ISA.RV64.VerifyWitness
