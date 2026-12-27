import BtcLean.Impl.ISA.RV64.AtomicCall

/-!
  # Atomic additions on RV64

  Go adds to a shared counter with the instruction amoadd.w.aqrl. It loads a
  word, adds to it and stores the sum as one step that no other goroutine can
  interrupt. Other goroutines may change the counter before and after it, so
  the proofs treat the instruction like a call: the old value may be any
  number, and only the counter changes.

  Checked claims:
  * The instruction alone, on a machine with one goroutine, meets the
    contract.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word State readLE storeLE reg)

/-- The state after the addition. Register `rd` has the old value of the
counter, which may be any number. -/
structure AtomicReply (rd rs : Nat) (s t : State) : Prop where
  /-- Execution continues with the next instruction. -/
  pc : t.pc = s.pc + 4
  /-- The old value is a word of 32 bits, extended by its sign. -/
  old : ∃ v : BitVec 32, t.regs rd = v.signExtend 64
  /-- The other registers keep their values. -/
  regs : ∀ i, i ≠ rd → t.regs i = s.regs i
  /-- Only the counter changes. -/
  mem : Changes [(reg s.regs rs, 4)] s.mem t.mem

/-- The library serves the atomic addition at the address `here`. -/
def Atomic (p : Permissions) (lib : Library) (here : Word) (rd rs rt : Nat) : Prop :=
  ∀ s : State, s.pc = here → AtomicCall p rd rs rt s → Answers lib s (AtomicReply rd rs s)

/-- The state after the addition on a machine with one goroutine. -/
def added (rd rs rt : Nat) (s : State) : State :=
  let old : BitVec 32 := (readLE s.mem (reg s.regs rs) 4).truncate 32
  { pc := s.pc + 4, regs := fun i => if i = rd then old.signExtend 64 else s.regs i,
    mem := storeLE 4 s.mem (reg s.regs rs) (old.signExtend 64 + reg s.regs rt) }

/-- The addition alone is one of the replies that the contract allows. -/
theorem added_reply (rd rs rt : Nat) (s : State) : AtomicReply rd rs s (added rd rs rt s) :=
  ⟨rfl, ⟨_, ite_eq_left rfl⟩, fun _ ne => ite_eq_right ne,
    .store (base := reg s.regs rs) (size := 4) (off := 0) (List.mem_singleton_self _)
      (by decide) (BitVec.add_zero _).symm _ _⟩

end BtcLean.Impl.ISA.RV64
