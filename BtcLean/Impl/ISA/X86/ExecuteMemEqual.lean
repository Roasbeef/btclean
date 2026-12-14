import BtcLean.Impl.ISA.X86.VectorFrame
import BtcLean.Impl.ISA.X86.ExecuteEqualWords

/-!
  # The twenty-byte scalar comparison in x86-64 btcd

  Checked claims:
  * The checked entry and three possible word comparisons read
    only the two caller-provided 20-byte ranges and the saved link.
  * The return sets AL to one exactly for matching bytes.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

variable {a b : Word}

/-- Comparing distinct pointers to twenty readable bytes reaches
the scalar loop without consulting the processor feature flags. -/
theorem beginEqual (mapped : Mapped btcdAMD64MemEqualBase btcdAMD64MemEqual m)
    (ex : UserSpan p.executable btcdAMD64MemEqualBase btcdAMD64MemEqual.size)
    (body : Mapped btcdAMD64MemEqualBodyBase btcdAMD64MemEqualBody m)
    (exec : UserSpan p.executable btcdAMD64MemEqualBodyBase btcdAMD64MemEqualBody.size)
    (distinct : a ≠ b) (left : r 0 = a) (right : r 3 = b) (len : r 1 = 20) :
    CheckedArrives p ⟨btcdAMD64MemEqualBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64MemEqualBodyBase + 224 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ t.regs 6 = a ∧ t.regs 7 = b ∧ t.regs 3 = 20) := by
  x86_block mapped
  rw [left, right, ite_eq_left (by simp [distinct])]
  x86_block mapped
  x86_block body
  rw [len, ite_eq_right (by decide)]
  x86_block body
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, left, right, rfl⟩

/-- The scalar loop either returns zero early or compares the final
overlapping word. Only the low byte of RAX reports the result. -/
theorem compareTwenty (body : Mapped btcdAMD64MemEqualBodyBase btcdAMD64MemEqualBody m)
    (exec : UserSpan p.executable btcdAMD64MemEqualBodyBase btcdAMD64MemEqualBody.size)
    (left : r 6 = a) (right : r 7 = b) (len : r 3 = 20)
    (lhs : UserSpan p.readable a 20) (rhs : UserSpan p.readable b 20)
    (link : UserSpan p.readable (r 4) 8) (user : (readLE m (r 4) 8).toNat < 2 ^ 47) :
    RunToRet (some p) ⟨btcdAMD64MemEqualBodyBase + 224, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ ((t.regs 0).truncate 8 = 1 ↔ ∀ j : Nat, j < 20 →
        m (a + word j) = m (b + word j)) ∧
      ((t.regs 0).truncate 8 = 0 ∨ (t.regs 0).truncate 8 = 1)) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64MemEqualBodyBase btcdAMD64MemEqualBody.size) :=
    Need.some.mpr exec
  simp only [← equalWords]
  x86_block body
  rw [len, ite_eq_right (by decide)]
  x86_block body
  simp only [left, right, VectorFrame.zeroAdd, VectorFrame.addZero, beq_iff_eq]
  refine ⟨?_, ?_, ?_⟩
  · simpa [word] using lhs.field 0 8 (by decide)
  · simpa [word] using rhs.field 0 8 (by decide)
  split
  · rename_i lo
    x86_block body
    rw [len, ite_eq_right (by decide)]
    x86_block body
    simp only [VectorFrame.zeroAdd, VectorFrame.addZero, beq_iff_eq]
    refine ⟨lhs.field 8 8 (by decide), rhs.field 8 8 (by decide), ?_⟩
    split
    · rename_i mid
      x86_block body
      x86_block body
      have low (x y : Word) : (x &&& ~~~255 ||| y).truncate 8 = y.truncate 8 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        interval_cases i <;> simp
      simp only [VectorFrame.zeroAdd, show (8 + (8 + (20 - 8 - 8 + -8)) : Word) = 12 by
        decide, beq_iff_eq, low, lo, mid, true_and]
      refine ⟨lhs.field 12 8 (by decide), rhs.field 12 8 (by decide), link, user, ?_⟩
      split <;> rename_i final <;> simp only [final] <;> decide
    · rename_i bad
      x86_block body
      exact ⟨link, user, iff_of_false id (fun all => bad all.2.1)⟩
  · rename_i bad
    x86_block body
    exact ⟨link, user, iff_of_false id (fun all => bad all.1)⟩

/-- At two distinct readable addresses the linked twenty-byte
comparison returns exactly the bytewise test in AL, with unchanged
memory and preserved caller state. -/
theorem memEqual (mapped : Mapped btcdAMD64MemEqualBase btcdAMD64MemEqual m)
    (ex : UserSpan p.executable btcdAMD64MemEqualBase btcdAMD64MemEqual.size)
    (body : Mapped btcdAMD64MemEqualBodyBase btcdAMD64MemEqualBody m)
    (exec : UserSpan p.executable btcdAMD64MemEqualBodyBase btcdAMD64MemEqualBody.size)
    (distinct : a ≠ b) (left : r 0 = a) (right : r 3 = b) (len : r 1 = 20)
    (lhs : UserSpan p.readable a 20) (rhs : UserSpan p.readable b 20)
    (link : UserSpan p.readable (r 4) 8) (user : (readLE m (r 4) 8).toNat < 2 ^ 47) :
    Returns p ⟨btcdAMD64MemEqualBase, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ ((t.regs 0).truncate 8 = 1 ↔ ∀ j : Nat, j < 20 →
        m (a + word j) = m (b + word j)) ∧
      ((t.regs 0).truncate 8 = 0 ∨ (t.regs 0).truncate 8 = 1)) := by
  obtain ⟨_, v, path, pc, top, bp, g, tls, lo, hi, heap, x, y, width⟩ :=
    beginEqual (fs := fs) (f := f) mapped ex body exec distinct left right len
  have run := compareTwenty (f := v.flags) (fs := v.fsBase) (m := v.mem)
    (by rw [heap]; exact body) exec x y width lhs rhs (by rw [top]; exact link)
    (by rw [top, heap]; exact user)
  rw [← pc] at run
  obtain ⟨before, t, last, decoded, step, ret⟩ := run
  refine ⟨before, t, path.trans last, decoded, step, ?_⟩
  rw [top, bp, g, tls, lo, hi, heap] at ret
  exact ret

end BtcLean.Impl.ISA.X86.Execute
