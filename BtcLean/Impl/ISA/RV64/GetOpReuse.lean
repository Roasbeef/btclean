import BtcLean.Impl.ISA.RV64.GetOpCapacity
import BtcLean.Impl.ISA.RV64.GetOpCopy
import BtcLean.Impl.ISA.Core.Filled
import BtcLean.Impl.ISA.Frame

/-!
  # Reusing the RV64 reader's output allocation

  If the payload fits, the linked reader skips the allocator entirely.
  The copy and zero-length paths meet at the final cursor update.

  Checked claims:
  * The vector retains its allocation and contains exactly the copied bytes.
  * The reader recovers the cursor from the caller's iterator after the copy.
  * The zero-length case reaches the same update with an empty vector.
-/

namespace BtcLean.Impl.ISA.RV64.GetOp

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 8192

variable {base vec src buf : Word} {w : Area} {m : Memory} {initial : Nat → Word}
  {n cap : Nat} {op : UInt8}

/-- The linked code can now publish the new cursor and opcode. -/
def Reused (base vec src buf : Word) (w : Area) (initial : Nat → Word) (m : Memory)
    (op : UInt8) (n cap : Nat) (s : State) : Prop :=
  s.pc = base + 182 ∧ HeldAt vec w initial s.regs ∧ s.regs 19 = word op.toNat ∧
    s.regs 20 = word n ∧ s.regs 9 = src ∧ Output.Filled m s.mem vec buf (buf + word cap) src n

/-- When the push fits the current allocation, the reader reaches the
cursor update with a filled vector, even for a push of zero bytes. -/
theorem reuse (s : State) (selected : Selected base vec src buf w initial m op n cap s)
    (image : Mapped base coreRV64GetOp m)
    (safe : DisjointRead buf n base coreRV64GetOp.size)
    (headerSafe : DisjointRead vec 24 base coreRV64GetOp.size)
    (apart : DisjointRead buf n src n) (protect : DisjointRead buf n vec 24)
    (iter : DisjointRead buf n w.iter 8) (pos : readLE m w.iter 8 = src)
    (header : Output.Header m vec buf buf (buf + word cap))
    (bound : n < 2 ^ 31) (fits : n ≤ cap) :
    Arrives s (Reused base vec src buf w initial m op n cap) := by
  obtain ⟨pc, r, mem⟩ := s
  obtain ⟨memEq, held, opcode, size, branch⟩ := selected
  dsimp only at memEq held opcode size branch
  subst mem
  rw [ite_eq_right (Nat.not_lt.mpr fits)] at branch
  by_cases empty : n = 0
  · rw [ite_eq_left empty] at branch
    subst n
    exact ⟨_, .refl, branch.1, held, opcode, size, branch.2, header.empty⟩
  rw [ite_eq_right empty] at branch
  obtain ⟨start, source, dest, limit⟩ := branch
  subst pc
  obtain ⟨⟨pc, a, heap⟩, path, pcEq, copied, _, _, regs⟩ :=
    copyReuse image safe apart bound (by omega) source dest limit
  dsimp only at pcEq copied regs
  subst pc
  apply Arrives.prepend path
  have hm := copied.1.mapped safe image
  have keep : HeldAt vec w initial a := by
    simp (disch := decide) only [HeldAt, regs]
    exact held
  have value := (regs 19 (by decide) (by decide) (by decide)).trans opcode
  have length := (regs 20 (by decide) (by decide) (by decide)).trans size
  have finish := (regs 11 (by decide) (by decide) (by decide)).trans limit
  have still := (copied.1 _ _ iter).trans pos
  rv_block hm
  rw [keep.2.1, still, keep.2.2.2.1, finish]
  have updated := mapped_store (off := 8) (n := 8) (v := buf + word n)
    headerSafe (by decide) hm
  rv_block updated
  exact ⟨_, .refl, rfl, keep, value, length, rfl, header.filled protect copied⟩

end BtcLean.Impl.ISA.RV64.GetOp
