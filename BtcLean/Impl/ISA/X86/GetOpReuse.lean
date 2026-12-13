import BtcLean.Impl.ISA.X86.GetOpCapacity
import BtcLean.Impl.ISA.X86.GetOpCopy
import BtcLean.Impl.ISA.Core.Filled
import BtcLean.Impl.ISA.Frame

/-!
  # Reusing the x86-64 reader's output allocation

  If the payload fits, the linked reader skips the allocator entirely.
  The copy and zero-length paths meet at the final cursor update.

  Checked claims:
  * The vector retains its allocation and contains exactly the copied bytes.
  * The reader recovers the cursor from the caller's iterator after the copy.
  * The zero-length case reaches the same update with an empty vector.
-/

namespace BtcLean.Impl.ISA.X86.GetOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 8192

variable {base vec src buf fs : Word} {w : Area} {m : Memory}
  {n cap : Nat} {op : UInt8}

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x
private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

private theorem prepend {s t : State} {post : State → Prop}
    (path : Reaches s t) (done : Arrives t post) : Arrives s post := by
  obtain ⟨u, trace, result⟩ := done
  exact ⟨u, path.trans trace, result⟩

/-- The linked code can now publish the new cursor and opcode. -/
def Reused (base vec src buf fs : Word) (w : Area) (m : Memory)
    (op : UInt8) (n cap : Nat) (s : State) : Prop :=
  s.pc = base + 262 ∧ HeldAt vec w s.regs ∧ s.fsBase = fs ∧ s.regs 14 = word op.toNat ∧
    s.regs 15 = word n ∧ s.regs 13 = src ∧ Output.Filled m s.mem vec buf (buf + word cap) src n

/-- When the push fits the current allocation, the reader reaches the
cursor update with a filled vector, even for a push of zero bytes. -/
theorem reuse (s : State) (selected : Selected base vec src buf fs w m op n cap s)
    (image : Mapped base coreAMD64GetOp m)
    (safe : DisjointRead buf n base coreAMD64GetOp.size)
    (headerSafe : DisjointRead vec 24 base coreAMD64GetOp.size)
    (apart : DisjointRead buf n src n) (protect : DisjointRead buf n vec 24)
    (iter : DisjointRead buf n w.iter 8) (cursor : DisjointRead vec 24 w.iter 8)
    (pos : readLE m w.iter 8 = src)
    (header : Output.Header m vec buf buf (buf + word cap))
    (bound : n < 2 ^ 31) (fits : n ≤ cap) :
    Arrives s (Reused base vec src buf fs w m op n cap) := by
  obtain ⟨pc, r, flags, mem, segment⟩ := s
  obtain ⟨memEq, held, seg, opcode, size, branch⟩ := selected
  dsimp only at memEq held seg opcode size branch
  subst mem segment
  rw [ite_eq_right (Nat.not_lt.mpr fits)] at branch
  by_cases empty : n = 0
  · rw [ite_eq_left empty] at branch
    subst n
    exact ⟨_, .refl, branch.1, held, rfl, opcode, size, branch.2, header.empty⟩
  rw [ite_eq_right empty] at branch
  obtain ⟨start, source, dest, zero, limit⟩ := branch
  subst pc
  obtain ⟨⟨pc, a, f, heap, seg⟩, path, pcEq, copied, _, same, regs⟩ :=
    copyReuse (fs := fs) flags image safe apart bound (by omega) source dest zero limit
  dsimp only at pcEq copied same regs
  subst pc seg
  apply prepend path
  have hm := copied.1.mapped safe image
  have keep : HeldAt vec w a := by
    simp (disch := decide) only [HeldAt, regs]
    exact held
  have value := (regs 14 (by decide) (by decide)).trans opcode
  have length := (regs 15 (by decide) (by decide)).trans size
  have finish := (regs 9 (by decide) (by decide)).trans limit
  have still := (copied.1 _ _ iter).trans pos
  have data := (regs 1 (by decide) (by decide)).trans dest
  x86_block hm
  simp only [zeroAdd, addZero, data, finish]
  x86_block hm
  simp only [zeroAdd, keep.2.2.2]
  have updated := mapped_store (off := 8) (n := 8) (v := buf + word n)
    headerSafe (by decide) hm
  x86_block updated 262
  have reload := ((cursor.storeField 8 8 (by decide)).read_store heap (buf + word n)).trans still
  simp only [zeroAdd, addZero, keep.2.1]
  exact ⟨_, .refl, rfl, keep, rfl, value, length, reload, header.filled protect copied⟩

end BtcLean.Impl.ISA.X86.GetOp
