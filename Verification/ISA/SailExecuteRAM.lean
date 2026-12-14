import SailExecute
import BtcLean.Impl.ISA.RV64.EngineWitnessPush

/-!
  # The two-push btcd fixture in RV64 user RAM

  The existing fixture permits every read up to the end of the heap.
  Sail reserves a range below that heap for the interrupt controller.
  Remove read access to that range, keeping every byte, register and
  runtime response unchanged.

  Checked claims:
  * The stricter permissions allow only ordinary RAM for data.
  * The four allocations and subsequent error conversion still have
    the original response and the required storage permissions.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

namespace PushFixture

open EngineWitness (old live respond permissions Before initial engineReply pairReply
  mainReply altReply resumes enginePtr mainPtr pairPtrs returnedPtrs separate prior priorSpan)
open NewEngine (Objects Allocated StackAllocations roots StackSetup Setup ParserImage
  ParseInput Transaction Returned)
open Execute (PushSequenceEntry invoke DispatchStack dispatchBase)
open EngineWitness.Push (regs memory)
open Spend

/-- Permit data reads below the interrupt controller or in the heap. -/
def ram : Permissions :=
  { permissions with
    readable := fun a => a.toNat < 0x2000000 ∨ 0x4000000 ≤ a.toNat ∧ a.toNat < 0x4070000 }

/-- All permitted reads and writes use ordinary RV64 RAM. -/
theorem ordinary : UserRAM ram := by
  intro a h
  simp only [ram, permissions] at h
  omega

/-- Every range below the controller remains readable. -/
theorem below {a : Word} {n : Nat} (fit : a.toNat + n ≤ 0x2000000) :
    Span ram.readable a n :=
  EngineWitness.interval (by omega) (fun _ _ hi => .inl (hi.trans_le fit))

private theorem writableRead (x : Word) (h : permissions.writable x) : ram.readable x := by
  rcases h with stack | heap
  · exact .inl (stack.2.trans_le (by decide))
  exact .inr heap

private theorem allocation {keep : Word → Prop} {i n : Nat}
    (h : Before keep i) (le : i ≤ 6) (size : n ≤ 0x10000) :
    Allocated ram keep old (EngineWitness.window i) n := by
  obtain ⟨⟨nz, _, fresh⟩, write, align, apart⟩ := h.allocate le size
  exact ⟨⟨nz, write.mono writableRead, fresh⟩, write, align, apart⟩

/-- Both object allocations still return the first two heap windows. -/
theorem objects {r : Nat → Word} {m : Memory} : Objects ram live respond old r m := by
  constructor
  · intro s _ call
    exact ⟨_, engineReply call, resumes _ _ _, allocation initial (by decide) (by decide)⟩
  · intro vm t via s _ call
    rw [enginePtr via]
    exact ⟨_, pairReply call, resumes _ _ _,
      allocation (initial.add (by decide) (by decide)) (by decide) (by decide)⟩

/-- Both stack allocations still return the next two heap windows. -/
theorem stackAllocations {r : Nat → Word} {m : Memory} :
    StackAllocations ram live respond old r m := by
  intro vm pair u path
  obtain ⟨rfl, rfl⟩ := pairPtrs path
  have room : Before (roots live (EngineWitness.window 0) (EngineWitness.window 1)) 2 :=
    (initial.add (by decide) (by decide)).add (by decide) (by decide)
  constructor
  · intro s _ call
    exact ⟨_, mainReply call, resumes _ _ _, allocation room (by decide) (by decide)⟩
  · intro main v via s _ call
    rw [mainPtr via]
    exact ⟨_, altReply call, resumes _ _ _,
      allocation (room.add (by decide) (by decide)) (by decide) (by decide)⟩

/-- A conversion still copies into readable bytes. Its allocation
avoids the entire region before the sixth heap window. -/
theorem conversion (start : State) : NewEngine.Runtime ram respond (prior 5) start := by
  have sub : ram.Within permissions := by
    refine ⟨fun _ h => h, ?_, fun _ h => h⟩
    rintro _ (low | high)
    · exact low.trans_le (by decide)
    exact high.2
  intro s path pc image ty read
  obtain ⟨out, reply, resume, ⟨nz, readable, fresh⟩, align, gap, copied⟩ :=
    EngineWitness.conversion start s (path.mono sub) pc image ty (read.mono sub.2.1)
  refine ⟨out, reply, resume, ⟨nz, ⟨readable.1, ?_⟩, fresh⟩, align, gap, copied⟩
  intro i hi
  exact .inr ⟨le_trans (by decide : 0x4000000 ≤ (EngineWitness.window 5).toNat)
    (Nat.le_of_not_lt (fresh.2 i hi)), readable.2 i hi⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.PushFixture.ordinary
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.PushFixture.below
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.PushFixture.objects
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.PushFixture.stackAllocations
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.PushFixture.conversion

end PushFixture

end BtcLean.Impl.ISA.RV64.SailCheck
