import BtcLean.Impl.ISA.X86.AtomicCall

/-!
  # Atomic additions on x86-64

  The instruction `lock xadd %edx, 16(%rax)` loads a word of 32 bits, adds EDX
  to it and stores the sum as one step that no other goroutine can interrupt.
  EDX receives the old value. Other goroutines may change the counter before
  and after it, so the proofs treat the instruction like a call: the old value
  may be any number, the flags may be any, and only the counter changes.

  Checked claims:
  * The instruction alone, on a machine with one goroutine, meets the
    contract.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The state after the addition. EDX has the old value of the counter, which
may be any number, and the upper half of RDX is zero. -/
structure AtomicReply (s t : State) : Prop where
  /-- Execution continues with the next instruction. -/
  pc : t.pc = s.pc + 5
  /-- The old value is a word of 32 bits. -/
  old : ∃ v : BitVec 32, t.regs 2 = v.zeroExtend 64
  /-- The other registers keep their values. -/
  regs : ∀ i, i ≠ 2 → t.regs i = s.regs i
  /-- The segment base stays. -/
  fs : t.fsBase = s.fsBase
  /-- Only the counter changes. -/
  mem : Changes [(s.regs 0 + 16, 4)] s.mem t.mem

/-- The library serves the atomic addition at the address `here`. -/
def Atomic (p : Permissions) (lib : Library) (here : Word) : Prop :=
  ∀ s : State, s.pc = here → AtomicCall p s → Answers lib s (AtomicReply s)

/-- The state after the addition on a machine with one goroutine. -/
def added (s : State) : State :=
  let old : BitVec 32 := (readLE s.mem (s.regs 0 + 16) 4).truncate 32
  ⟨s.pc + 5, put s.regs 2 (old.zeroExtend 64), s.flags,
    storeLE 4 s.mem (s.regs 0 + 16) (old.zeroExtend 64 + s.regs 2), s.fsBase⟩

/-- The addition alone is one of the replies that the contract allows. -/
theorem added_reply (s : State) : AtomicReply s (added s) :=
  ⟨rfl, ⟨(readLE s.mem (s.regs 0 + 16) 4).truncate 32, by simp [added, put]⟩,
    fun _ ne => by simp [added, put, ne], rfl,
    .store (base := s.regs 0 + 16) (size := 4) (off := 0) (List.mem_singleton_self _)
      (by decide) (BitVec.add_zero _).symm _ _⟩

end BtcLean.Impl.ISA.X86
