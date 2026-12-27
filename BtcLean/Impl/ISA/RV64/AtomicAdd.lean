import BtcLean.Impl.ISA.RV64.AtomicCall

/-!
  # Atomic additions on RV64

  Go adds to a shared counter with the instruction amoadd.w.aqrl. It loads a
  word, adds to it and stores the sum as one step that no other goroutine can
  interrupt. Other goroutines may change the counter before and after it, so
  the proofs treat the instruction like a call: the old value may be any
  number, and only the counter changes.

  Checked claims:
  * A library that serves the instruction exists, and it is the instruction on
    a machine with one goroutine.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (State readLE storeLE reg)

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

/-- The library serves every atomic addition. -/
def Atomics (p : Permissions) (lib : Library) : Prop :=
  ∀ (rd rs rt : Nat) (s : State), AtomicCall p rd rs rt s →
    Answers lib s (AtomicReply rd rs s)

/-- The library that runs every atomic addition alone, without other
goroutines. -/
def atomicLibrary (p : Permissions) : Library where
  ready s := ∃ rd rs rt, AtomicCall p rd rs rt s
  reply s t := ∃ rd rs rt, AtomicCall p rd rs rt s ∧
    let old := (readLE s.mem (reg s.regs rs) 4).truncate 32
    t = { pc := s.pc + 4, regs := fun i => if i = rd then old.signExtend 64 else s.regs i,
          mem := storeLE 4 s.mem (reg s.regs rs) (old.signExtend 64 + reg s.regs rt) }

/-- This library serves the instruction, so the contract is not vacuous. -/
theorem atomicLibrary_atomics (p : Permissions) : Atomics p (atomicLibrary p) :=
  fun rd rs rt s call => by
    refine ⟨⟨rd, rs, rt, call⟩, ⟨_, rd, rs, rt, call, rfl⟩, ?_⟩
    rintro t ⟨rd', rs', rt', other, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := call.unique other
    exact ⟨rfl, ⟨_, ite_eq_left rfl⟩, fun i ne => ite_eq_right ne,
      .store (base := reg s.regs rs) (size := 4) (off := 0) (List.mem_singleton_self _)
        (by decide) (BitVec.add_zero _).symm _ _⟩

end BtcLean.Impl.ISA.RV64
