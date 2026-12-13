import BtcLean.Impl.ISA.X86.GetOpCapacity
import BtcLean.Impl.ISA.X86.GetOpCopy

/-!
  # Copying into the new x86-64 allocation

  The allocator returns a data pointer. The linked code reloads
  the source limit and length from its own frame and copies the
  entire push before testing the old pointer.

  Checked claims:
  * From the allocation continuation, a positive payload reaches the
    old buffer test after exactly the requested bytes have been copied.
  * The output references, decoded opcode, length and new allocation
    are available there. Disjoint reads retain their original values.
-/

namespace BtcLean.Impl.ISA.X86.GetOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 8192

variable {base vec src fresh fs : Word} {w : Area} {m : Memory} {r : Nat → Word}
  {n : Nat} {op : UInt8}

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x
private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The linked code tests whether it has to release the previous buffer
after successfully copying the whole payload. -/
def Copied (base vec src fresh fs : Word) (w : Area) (m : Memory)
    (op : UInt8) (n : Nat) (s : State) : Prop :=
  s.pc = base + 450 ∧ HeldAt vec w s.regs ∧ s.fsBase = fs ∧ s.regs 14 = word op.toNat ∧
    s.regs 15 = word n ∧ s.regs 8 = word n ∧ s.regs 0 = fresh ∧
    Copy.Prefix m s.mem src fresh n n

/-- The allocator's caller recovers the spills and copies the source
range to the new buffer. The old pointer has yet to be tested. -/
theorem afterAlloc (f : Flags) (hm : Mapped base coreAMD64GetOp m)
    (safe : DisjointRead fresh n base coreAMD64GetOp.size)
    (apart : DisjointRead fresh n src n) (bound : n < 2 ^ 31) (pos : 0 < n)
    (held : HeldAt vec w r) (length : readLE m w.sp 8 = word n)
    (limit : readLE m (w.sp + 8) 8 = src + word n)
    (opcode : r 14 = word op.toNat) (source : r 13 = src)
    (size : r 15 = word n) (result : r 0 = fresh) :
    Arrives ⟨base + 409, r, f, m, fs⟩
      (Copied base vec src fresh fs w m op n) := by
  have diff : src ≠ src + word n := by
    have h := mt (Copy.ptr_eq src bound (Nat.zero_le n)).mp (Nat.ne_of_gt pos)
    simpa [word] using Ne.symm h
  x86_block hm
  simp only [zeroAdd, addZero, held.1, length, limit, source]
  rw [ite_eq_right (by simpa using diff)]
  x86_block hm 432
  have run : ∀ (a : Nat → Word) flags, HeldAt vec w a →
      a 14 = word op.toNat → a 15 = word n → a 8 = word n → a 0 = fresh →
      a 13 = src → a 2 = 0 →
      Arrives ⟨base + 432, a, flags, m, fs⟩
        (Copied base vec src fresh fs w m op n) := by
    intro a flags keep code count saved pointer fromSrc zero
    obtain ⟨⟨pc, t, fl, out, seg⟩, path, whereAt, copied, _, segment, regs⟩ :=
      copyGrowth (fs := fs) flags hm safe apart bound pos fromSrc pointer zero count
    dsimp only at whereAt copied segment regs
    refine ⟨_, path, whereAt, ?_, segment, ?_, ?_, ?_, ?_, copied⟩
    · dsimp only
      simp (disch := decide) only [HeldAt, regs]
      exact keep
    · exact (regs 14 (by decide) (by decide)).trans code
    · exact (regs 15 (by decide) (by decide)).trans count
    · exact (regs 8 (by decide) (by decide)).trans saved
    · exact (regs 0 (by decide) (by decide)).trans pointer
  exact run _ _ held opcode size rfl result source rfl

end BtcLean.Impl.ISA.X86.GetOp
