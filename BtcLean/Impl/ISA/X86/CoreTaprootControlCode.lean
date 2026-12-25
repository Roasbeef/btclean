import BtcLean.Impl.ISA.X86.CoreTaprootPieces
import BtcLean.Impl.ISA.X86.WitnessProgramDigestCode

/-!
  # The control block in x86-64 VerifyWitnessProgram

  Checked claims:
  * A control block of 33 + 32 k bytes with k at most 128 passes the size
    test.
  * Every other size gives the error for the control block.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open StackBlock (spots)
open Witness (Linked programEntry)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp src ptr row err : Word} {r : Nat → Word} {f : Flags}
  {n k len : Nat}

/-- The header of the last of `n + 1` items. -/
private theorem lastRow :
    (word (n + 1) + (word (n + 1) <<< 1 + 18446744073709551613#64)) <<< 3 = word (24 * n) := by
  have : word (n + 1) = word n + 1#64 := (Counts.add (n := n) (k := 1)).symm
  rw [this, show 24 * n = n * 24 by ring]
  have mul : word (n * 24) = word n * 24#64 := by simp [word, BitVec.ofNat_mul]
  rw [mul]
  bv_decide

/-- The length without the first 33 bytes. -/
private theorem shorter (long : 33 ≤ len) :
    word len + 18446744073709551583#64 = word (len - 33) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' long
  rw [← Counts.add, BitVec.add_assoc, show (word 33 + 18446744073709551583#64 : Word) = 0#64 by
    decide, BitVec.add_zero, Nat.add_sub_cancel]

/-- A control block with a valid size. -/
theorem controlFits (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64)
    (count : readLE m (sp + 32#64) 8 = word (n + 1)) (rows : r 14 = src)
    (at_ : row = src + word (24 * n)) (read : UserSpan p.readable row 16)
    (first : readLE m row 8 = ptr) (last : readLE m (row + 8#64) 8 = ptr + word len)
    (size : len = 33 + 32 * k) (depth : k ≤ 128) :
    CheckedArrives p ⟨programEntry + 1402, r, f, m, fs⟩ (fun t =>
      t.pc = programEntry + 1613 ∧ t.fsBase = fs ∧ t.regs 1 = ptr ∧ t.regs 2 = word (24 * n) ∧
      t.regs 12 = row ∧ (∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 12 → t.regs j = r j) ∧
      Changes (spots sp [(24#64, 8)]) m t.mem ∧ readLE t.mem (sp + 24#64) 8 = 0) := by
  have whole := linked
  have ex := (linkedPiece linked .size).2
  replace linked := (linkedPiece linked .size).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 1402 = Piece.size.base + 0 by decide]
  have r0 : UserSpan p.readable row 8 := read.head 8 (by decide)
  have r8 : UserSpan p.readable (row + 8#64) 8 := read.at_ 8 8 (by decide)
  have next : src + (word (24 * n) + 8#64) = row + 8#64 := by rw [at_, BitVec.add_assoc]
  have length : ptr + (word len + (-ptr + 18446744073709551583#64)) = word (32 * k) := by
    rw [show 32 * k = len - 33 by omega, ← shorter (len := len) (by omega)]
    generalize word len = w
    bv_decide
  have value : (word (32 * k)).toNat = 32 * k := Counts.value (by omega)
  have fits : (decide ((word (32 * k)).toNat < (4096#64).toNat) || word (32 * k) == 4096#64) =
      true := by
    rw [value, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    rcases Nat.lt_or_ge k 128 with lt | ge
    · exact .inl (by change _ < 4096; omega)
    · obtain rfl : k = 128 := by omega
      exact .inr rfl
  have last : readLE m (row + 8#64) 8 = ptr + word len := last
  x86_steps 1 linked ex room [frame, count, rows, lastRow, ← at_, next, first, last,
    BitVec.add_assoc, length, fits, ↓reduceIte]
  refine enterPiece .commit 0 whole (by decide) fun linked ex => ?_
  simp only [Piece.image] at linked ex
  have rest : (word (32 * k) &&& 31#64).truncate 32 = 0#32 := by
    rw [show word (32 * k) = word k * 32#64 by simp [word, BitVec.ofNat_mul, BitVec.mul_comm]]
    bv_decide
  have yes : (!BitVec.zeroExtend 64 0#32 == 0#64) = false := by decide
  x86_steps 2 linked ex room [frame, rest, yes, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl, rfl,
    fun j zero one two last => by simp [put_apply, zero, one, two, last], by spot_changes,
    by rw [StackReads.eight]; rfl⟩

/-- The two tests accept only the lengths 33, 65 and so on up to 4129. -/
private theorem tests (small : len < 2 ^ 32)
    (near : (word len + 18446744073709551583#64).toNat ≤ 4096)
    (even : ((word len + 18446744073709551583#64) &&& 31#64).truncate 32 = 0#32) :
    33 ≤ len ∧ len ≤ 4129 ∧ (len - 33) % 32 = 0 := by
  have long : 33 ≤ len := by
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at near
    omega
  rw [shorter long] at near even
  have value : (word (len - 33)).toNat = len - 33 := Counts.value (by omega)
  refine ⟨long, by omega, ?_⟩
  have := congrArg BitVec.toNat even
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and, value,
    BitVec.toNat_ofNat] at this
  rw [show (31 % 2 ^ 64 : Nat) = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod] at this
  omega

/-- A weaker condition holds at the same point. -/
private theorem relax {s : State} {P Q : State → Prop} (h : CheckedArrives p s P)
    (weak : ∀ t, P t → Q t) : CheckedArrives p s Q :=
  ⟨h.1, h.2.imp fun t done => ⟨done.1, weak t done.2⟩⟩

/-- The error for the control block. -/
private theorem controlError (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64) (status : r 13 = err) (some : err ≠ 0)
    (write : UserSpan p.writable err 4) (empty : readLE m (sp + 140#64) 4 = 0)
    (gap : DisjointRead err 4 (sp + 140#64) 4) :
    CheckedArrives p ⟨programEntry + 1450, r, f, m, fs⟩ (fun t =>
      t.pc = programEntry + 300 ∧ t.fsBase = fs ∧ t.regs 0 = 0 ∧ (∀ j, j ≠ 0 → t.regs j = r j) ∧
      t.mem = storeLE 1 (storeLE 4 m err 47) (sp + 56#64) (r 15)) := by
  have ex := (linkedPiece linked .size).2
  replace linked := (linkedPiece linked .size).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 1450 = Piece.size.base + 48 by decide]
  have none : (err == 0#64) = false := beq_false_of_ne some
  have kept : readLE (storeLE 4 m err 47#64) (sp + 140#64) 4 = 0 :=
    ((storeLE_changes (n := 4)).read (.single gap)).trans empty
  x86_steps 4 linked ex room [frame, status, none, kept, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl,
    fun j zero => by simp [put_apply, zero], rfl⟩

/-- A control block with another size. -/
theorem controlBad (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64)
    (count : readLE m (sp + 32#64) 8 = word (n + 1)) (rows : r 14 = src)
    (at_ : row = src + word (24 * n)) (read : UserSpan p.readable row 16)
    (first : readLE m row 8 = ptr) (last : readLE m (row + 8#64) 8 = ptr + word len)
    (small : len < 2 ^ 32) (other : ¬(33 ≤ len ∧ len ≤ 4129 ∧ (len - 33) % 32 = 0))
    (status : r 13 = err) (some : err ≠ 0) (write : UserSpan p.writable err 4)
    (empty : readLE m (sp + 140#64) 4 = 0) (gap : DisjointRead err 4 (sp + 140#64) 4) :
    CheckedArrives p ⟨programEntry + 1402, r, f, m, fs⟩ (fun t => ∃ heap,
      t.pc = programEntry + 300 ∧ t.fsBase = fs ∧ t.regs 0 = 0 ∧ t.regs 4 = r 4 ∧
      t.regs 5 = r 5 ∧ Changes (spots sp [(24#64, 8)]) m heap ∧
      t.mem = storeLE 1 (storeLE 4 heap err 47) (sp + 56#64) (r 15)) := by
  have whole := linked
  have ex := (linkedPiece linked .size).2
  replace linked := (linkedPiece linked .size).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 1402 = Piece.size.base + 0 by decide]
  have r0 : UserSpan p.readable row 8 := read.head 8 (by decide)
  have r8 : UserSpan p.readable (row + 8#64) 8 := read.at_ 8 8 (by decide)
  have next : src + (word (24 * n) + 8#64) = row + 8#64 := by rw [at_, BitVec.add_assoc]
  have none : (err == 0#64) = false := beq_false_of_ne some
  let v := word len + 18446744073709551583#64
  have length : ptr + (word len + (-ptr + 18446744073709551583#64)) = v := by
    simp only [v]
    generalize word len = w
    bv_decide
  x86_steps 1 linked ex room [frame, count, rows, lastRow, ← at_, next, first, last,
    BitVec.add_assoc, length]
  by_cases near : (decide (v.toNat < (4096#64).toNat) || v == 4096#64) = true
  · have near' : v.toNat ≤ 4096 := by
      rw [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at near
      rcases near with lt | eq
      · exact Nat.le_of_lt lt
      · rw [eq]
        decide
    have odd : (!BitVec.zeroExtend 64 (BitVec.truncate 32 (v &&& 31#64)) == 0#64) = true := by
      have rest : (v &&& 31#64).truncate 32 ≠ 0#32 := fun zero => other (tests small near' zero)
      generalize (v &&& 31#64).truncate 32 = w at *
      bv_decide
    rw [ite_eq_left near]
    refine enterPiece .commit 0 whole (by decide) fun linked ex => ?_
    simp only [Piece.image] at linked ex
    x86_steps 2 linked ex room [frame, odd, ↓reduceIte]
    generalize hv : BitVec.zeroExtend 64 (BitVec.truncate 32 (v &&& 31#64)) = low
    have keep : Changes (spots sp [(24#64, 8)]) m (storeLE 8 m (sp + 24#64) low) :=
      (storeLE_changes (n := 8)).mono (by simp [spots])
    have empty' : readLE (storeLE 8 m (sp + 24#64) low) (sp + 140#64) 4 = 0 :=
      (keep.read (.single (SlotsApart.spots (sp := sp) (r := (24#64, 8)) (s := (140#64, 4))
        (by decide)).reads)).trans empty
    rw [show Piece.commit.base + 18446744073709551469#64 = programEntry + 1450 by decide]
    refine relax (controlError (whole.slots room keep (by decide)) room ?_ ?_ some write empty' gap)
      fun t ⟨pc, tls, zero, regs, mem⟩ => ⟨_, pc, tls, zero, regs 4 (by decide), ?_, keep, mem⟩
    · simp [put_apply, frame]
    · simp [put_apply, status]
    · simp [regs, put_apply, frame]
  · rw [ite_eq_right near, show Piece.size.base + 48#64 = programEntry + 1450 by decide]
    refine relax (controlError whole room ?_ ?_ some write empty gap)
      fun t ⟨pc, tls, zero, regs, mem⟩ => ⟨m, pc, tls, zero, regs 4 (by decide), ?_, .refl, mem⟩
    · simp [put_apply, frame]
    · simp [put_apply, status]
    · simp [regs, put_apply, frame]

end BtcLean.Impl.ISA.X86.CoreTaproot
