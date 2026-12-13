import BtcLean.Impl.ISA.RV64.WitnessCopy

/-!
  # Starting the RV64 witness copy

  The allocation response can change the caller-saved registers.
  The source, length and output vector live in saved registers.

  Checked claims:
  * A positive program length selects the copy loop.
  * The loop transfers the program and leaves the three output
    pointers ready for the linked vector stores.
-/

namespace BtcLean.Impl.ISA.RV64.Verify.Witness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp guard data stop : Word} {r regs : Nat → Word} {m heap : Memory}
  {p : Permissions} {bytes : List UInt8}

variable {src dst : Word} {n : Nat}

/-- The source range and output arguments in saved registers across
the call to operator new. -/
def Pending (r regs : Nat → Word) (sp guard src : Word) (n : Nat) : Prop :=
  Live r regs sp guard ∧ regs 9 = r 12 ∧ regs 18 = src ∧ regs 19 = word n ∧
    regs 20 = word n ∧ regs 21 = src + word n

/-- All three header fields are ready for assignment into the
caller's program vector. -/
def Ready (r regs : Nat → Word) (sp guard dst : Word) (n : Nat) : Prop :=
  Live r regs sp guard ∧ regs 9 = r 12 ∧ regs 16 = dst ∧ regs 12 = dst + word n ∧
    regs 20 = dst + word n

/-- After the allocator returns, a nonempty source goes directly
to the byte copy with the requested end pointer in a2. -/
theorem beginCopy (mapped : Text.Mapped base coreRV64IsWitnessProgram m)
    (ex : TextAccess p base coreRV64IsWitnessProgram.size)
    (pending : Pending r regs sp guard src n) (ptr : regs 10 = dst)
    (bound : n < 2 ^ 31) (pos : 0 < n) :
    CheckedArrives p ⟨base + 248, regs, m⟩ (fun t =>
      t.pc = base + 264 ∧ t.mem = m ∧ t.regs 14 = src ∧ t.regs 15 = dst ∧
      Ready r t.regs sp guard dst n) := by
  obtain ⟨live, vec, source, length, size, stop⟩ := pending
  have ne : src + word n ≠ src := by
    have cmp := mt (Copy.ptr_eq src bound (show 0 ≤ n by omega)).mp (by omega)
    simpa [word] using cmp
  rv_block mapped
  rw [stop, source, ite_eq_right (by simpa using ne)]
  rv_block mapped 264
  refine ⟨_, .refl, rfl, rfl, ?_, ?_, ?_⟩
  · exact source
  · exact ptr
  simp (config := { decide := true }) only [Ready, Live, put_apply, ↓reduceIte]
  rw [vec, ptr, length, size, BitVec.add_comm (word n)]
  exact ⟨live, rfl, rfl, rfl, rfl⟩

/-- The linked copy writes exactly the requested bytes and preserves
the output pointers and live registers through its last branch. -/
theorem copy (mapped : Text.Mapped base coreRV64IsWitnessProgram m)
    (safe : DisjointRead dst n base coreRV64IsWitnessProgram.size)
    (apart : DisjointRead dst n src n) (bound : n < 2 ^ 31) (pos : 0 < n)
    (ex : TextAccess p base coreRV64IsWitnessProgram.size)
    (read : Span p.readable src n) (write : Span p.writable dst n)
    (pending : Pending r regs sp guard src n) (ptr : regs 10 = dst) :
    CheckedArrives p ⟨base + 248, regs, m⟩ (fun t =>
      t.pc = base + 280 ∧ Copy.Prefix m t.mem src dst n n ∧ Ready r t.regs sp guard dst n) := by
  obtain ⟨⟨pc, rs, heap⟩, first, dest, same, source, target, ready⟩ :=
    beginCopy mapped ex pending ptr bound pos
  dsimp only at dest same source target ready
  subst pc heap
  obtain ⟨t, trace, addr, done, _, _, held⟩ := copyProgram mapped safe apart bound pos ex read
    write source target ready.2.2.2.1
  refine ⟨t, first.trans trace, addr, done, ?_⟩
  simpa (disch := decide) only [Ready, Live, held] using ready

end BtcLean.Impl.ISA.RV64.Verify.Witness
