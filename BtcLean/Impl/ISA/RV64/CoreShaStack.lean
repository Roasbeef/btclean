import BtcLean.Impl.ISA.RV64.CoreShaEntry
import BtcLean.Impl.ISA.RV64.WideTactic

/-!
  # The stack of a hash function in Core on RV64

  The contracts of the hash functions grant 4 KiB below the stack pointer. The
  code of each function uses a smaller part next to the stack pointer.

  Checked claims:
  * The part belongs to the function.
  * It is apart from every range that is apart from the 4 KiB.
  * Changes of the part are changes of the 4 KiB.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSha

open BtcLean.Impl.Btcd.RiscV (Word State)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {s t : State} {a : Word} {n : Nat}

/-- A part of the stack that the contract grants. -/
theorem stack_part (top : (s.regs 2).toNat % 16 = 0) (read : Span p.readable (s.regs 2 - 4096) 4096)
    (write : Span p.writable (s.regs 2 - 4096) 4096) (d : Nat) (le : d ≤ 4096)
    (even : d % 16 = 0) :
    Owned p.readable p.writable 16 (s.regs 2 - BitVec.ofNat 64 d, d) := by
  have at_ : s.regs 2 - BitVec.ofNat 64 d = s.regs 2 - 4096 + BitVec.ofNat 64 (4096 - d) := by
    generalize s.regs 2 = sp
    bv_omega
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> dsimp only
  · generalize s.regs 2 = sp at *
    bv_omega
  · exact at_ ▸ read.field (4096 - d) d (by omega)
  · exact at_ ▸ write.field (4096 - d) d (by omega)

/-- It is apart from everything that is apart from the whole stack. -/
theorem stack_apart (h : Below s a n) (d : Nat) (le : d ≤ 4096) :
    Apart (s.regs 2 - BitVec.ofNat 64 d, d) (a, n) := by
  refine (Apart.of_reads (r := (a, n)) h).mono fun x hit => ?_
  simp only [Hits] at hit ⊢
  generalize s.regs 2 = sp at *
  bv_omega

/-- The changes of the code are changes that the contract allows. -/
theorem stack_changes {rs qs : List (Word × Nat)} (d : Nat) (le : d ≤ 4096)
    (h : Changes rs s.mem t.mem)
    (sub : ∀ r ∈ rs, r = (s.regs 2 - BitVec.ofNat 64 d, d) ∨ r ∈ qs)
    (top : (s.regs 2 - 4096, 4096) ∈ qs) : Changes qs s.mem t.mem := by
  refine h.parts fun r mem => ?_
  rcases sub r mem with rfl | mem
  · refine ⟨_, top, fun x hit => ?_⟩
    simp only [Hits] at hit ⊢
    generalize s.regs 2 = sp at *
    bv_omega
  · exact ⟨r, mem, .refl⟩

end BtcLean.Impl.ISA.RV64.CoreSha
