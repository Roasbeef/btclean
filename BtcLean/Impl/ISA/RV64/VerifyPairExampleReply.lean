import BtcLean.Impl.ISA.RV64.VerifyPairExampleEntry

/-!
  # RV64 runtime for the two-push fixture

  Both one-byte stack allocations use the same machine link and size.
  The allocator therefore remembers the most recent header size in
  one private byte. Client instructions cannot access that byte.
  The external responses inspect no payload or verdict.

  Checked claims:
  * Only a header allocation can update the private tag.
  * Checked instructions keep the tag unchanged.
  * The four fill requests receive the required 32-byte zero stores.
-/

namespace BtcLean.Impl.ISA.RV64.VerifyPairExample

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (interval separate Segment)
open Verify
open VerifyWitness (sp low fill away)

set_option maxRecDepth 16384

/-- The runtime alone owns this byte beyond the client address ranges. -/
def tag : Word := 0x90000000

/-- The client has no access to the tag, which belongs to no protected span. -/
theorem tagPrivate :
    ¬live tag ∧ ¬permissions.readable tag ∧ ¬permissions.writable tag ∧
      ¬permissions.executable tag := by
  simp [permissions, live, tag]

/-- Every checked client path preserves the allocator tag. -/
theorem tagFrame {s t : State} (steps : CheckedTrace permissions s t) :
    t.mem tag = s.mem tag :=
  steps.frame tagPrivate.2.2.1

/-- A header request can change only the allocator's private byte
and can only record the requested header size. -/
def AllocatorPermit (s : State) (x : Word) (v : BitVec 8) : Prop :=
  s.pc = coreRV64OperatorNewBase ∧ s.regs 2 = child sp + -112 ∧
    s.regs 1 = coreRV64StackCopyBase + 446 ∧ (s.regs 10 = 24 ∨ s.regs 10 = 48) ∧
    x = tag ∧ v = (s.regs 10).truncate 8

/-- Record the size in the private byte and return the new array. -/
def reserve (s : State) (ptr : Word) : State :=
  { VerifyWitness.allocate s ptr with
    mem := fun x => if x = tag then (s.regs 10).truncate 8 else s.mem x }

/-- The one-byte reader uses the replay address. Larger requests
would use the separate virtual reader pool. -/
def readerPtr (n : Word) : Word := if n = 1 then 0x5000 else 0x1000000

/-- The reader and array requests have different links. Only the two
stack payload requests have identical arguments and need the tag. -/
def allocation (s : State) : Option State :=
  if s.regs 1 = coreRV64GetOpBase + 318 then
    some (VerifyWitness.allocate s (readerPtr (s.regs 10)))
  else if s.regs 1 = coreRV64StackCopyBase + 446 then
    if s.regs 10 = 24 then some (reserve s 0x5600)
    else if s.regs 10 = 48 then some (reserve s 0x9400)
    else none
  else if s.regs 1 = coreRV64StackCopyBase + 152 ∧ s.regs 10 = 1 then
    if s.mem tag = 24 then some (VerifyWitness.allocate s 0x5800)
    else if s.mem tag = 48 then some (VerifyWitness.allocate s 0x9600)
    else none
  else none

/-- The caller supplies the bounded fill, the five allocations and
the matching sized deletes. No memmove response is present. -/
def respond (s : State) : Option State :=
  if s.pc = fill ∧ s.regs 11 = 0 ∧ s.regs 12 = 32 then
    some ⟨s.regs 1, s.regs, storeLE 32 s.mem (s.regs 10) 0⟩
  else if s.pc = coreRV64OperatorNewBase ∧ s.regs 2 = child sp + -112 then
    allocation s
  else if s.pc = coreRV64SizedDeleteBase ∧
      ((s.regs 2 = child sp + -112 ∧ s.regs 1 = coreRV64StackCopyBase + 356 ∧
        s.regs 10 = 0x5600 ∧ s.regs 11 = 24) ∨
       (s.regs 2 = child sp ∧ s.regs 1 = coreRV64EvalScriptBase + 606 ∧
        s.regs 10 = 0x5000 ∧ s.regs 11 = 1) ∨
       (s.regs 2 = sp ∧ s.regs 1 = coreRV64VerifyScriptBase + 448 ∧
        (s.regs 10 = 0x5800 ∨ s.regs 10 = 0x9600) ∧ s.regs 11 = 1) ∨
       (s.regs 2 = sp ∧ s.regs 1 = coreRV64VerifyScriptBase + 472 ∧
        s.regs 10 = 0x9400 ∧ s.regs 11 = 48)) then
    some ⟨s.regs 1, s.regs, s.mem⟩
  else none

variable {s t : State}

/-- The reached operator new call at the nested frame uses the allocator. -/
theorem allocateAt (pc : s.pc = coreRV64OperatorNewBase) (top : s.regs 2 = child sp + -112) :
    respond s = allocation s := by
  rw [respond, ite_eq_right (fun h => (by decide : coreRV64OperatorNewBase ≠ fill)
    (pc.symm.trans h.1)), ite_eq_left ⟨pc, top⟩]

/-- Every memory change made by an operator new response is an
explicitly permitted write of the header size to the allocator tag. -/
theorem allocatorWrites (pc : s.pc = coreRV64OperatorNewBase) (reply : respond s = some t)
    {x : Word} (change : t.mem x ≠ s.mem x) : AllocatorPermit s x (t.mem x) := by
  have top : s.regs 2 = child sp + -112 := by
    suffices s.regs 2 = child sp + -112 ∧ allocation s = some t from this.1
    simpa [respond, pc, show coreRV64OperatorNewBase ≠ fill by decide,
      show coreRV64OperatorNewBase ≠ coreRV64SizedDeleteBase by decide] using reply
  rw [allocateAt pc top, allocation] at reply
  split_ifs at reply <;> simp only [Option.some.injEq] at reply
  all_goals first | contradiction | subst t
  all_goals try exact (change rfl).elim
  all_goals
    have addr : x = tag := by
      by_contra bad
      exact change (ite_eq_right bad)
    subst x
    refine ⟨pc, top, by assumption, by first | left; assumption | right; assumption, rfl, ?_⟩
    simp [reserve]

/-- Every resolved zero-fill request gets the specified 32-byte store. -/
theorem fills : Memset.Runtime permissions fill respond := by
  intro s req
  obtain ⟨pc, _, _, zero, size, _⟩ := req
  refine ⟨⟨s.regs 1, s.regs, storeLE 32 s.mem (s.regs 10) 0⟩, ?_, rfl, rfl,
    fun _ _ => rfl, fun _ _ _ => rfl⟩
  rw [respond, ite_eq_left ⟨pc, zero, size⟩]

end BtcLean.Impl.ISA.RV64.VerifyPairExample
