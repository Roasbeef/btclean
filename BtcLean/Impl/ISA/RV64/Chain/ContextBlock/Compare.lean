import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.CopyExpected
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.FirstInput

/-!
  # The comparison of the first script in ContextualCheckBlock of Core on RV64

  Checked claims:
  * `compareBytes`: the byte loop decides whether one text starts with the other one.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap mid : Memory}
  {r u v : Nat → Word} {cell n e d : Word} {x y : UInt8} {xs ys : List UInt8}

/-- The registers that the comparison keeps. -/
abbrev compared : List Nat := [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 24]

/-- The program compares bytes as words. -/
private theorem same_byte (x y : UInt8) :
    x.toBitVec.setWidth 64 = y.toBitVec.setWidth 64 ↔ x = y := by
  rw [← BitVec.toNat_inj, BitVec.toNat_setWidth_of_le (by decide),
    BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_inj, UInt8.toBitVec_inj]

set_option maxRecDepth 65536 in
/-- One round of the comparison. -/
private theorem round (code : Linked p CoreBlockRV64.image heap)
    (one : Shown p.readable 1 (e, 1)) (two : Shown p.readable 1 (d, 1))
    (first : readLE heap e 1 = x.toBitVec.setWidth 64)
    (second : readLE heap d 1 = y.toBitVec.setWidth 64) (u15 : u 15 = e) (u14 : u 14 = d) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 560#64, u, heap⟩ fun t =>
      t.mem = heap ∧ Keeps compared t.regs u ∧
      (t.pc = coreRV64ContextualCheckBlockBase + 572#64 ∧ x ≠ y ∨ x = y ∧
        t.pc = (if u 11 = e + 1#64 then coreRV64ContextualCheckBlockBase + 1218#64
          else coreRV64ContextualCheckBlockBase + 560#64) ∧
        t.regs 15 = e + 1#64 ∧ t.regs 14 = d + 1#64 ∧ t.regs 11 = u 11) := by
  have code' := code .contextualCheckBlock
  rv_run code' 552 572
  simp only [same_byte]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · subst yes
    rv_run code' 560 1218
    by_cases last : u 11 = e + 1#64
    · rw [ite_eq_left last]
      refine .done ⟨rfl, by dsimp only; rv_keeps, .inr ⟨rfl, ?_, by dsimp only; rv_fact,
        by dsimp only; rv_fact, by dsimp only; rv_fact⟩⟩
      rw [ite_eq_left last]
      rfl
    · rw [ite_eq_right last]
      refine .done ⟨rfl, by dsimp only; rv_keeps, .inr ⟨rfl, ?_, by dsimp only; rv_fact,
        by dsimp only; rv_fact, by dsimp only; rv_fact⟩⟩
      rw [ite_eq_right last]
      rfl
  · exact .done ⟨rfl, by dsimp only; rv_keeps, .inl ⟨rfl, no⟩⟩

/-- The rest of a text. -/
private theorem rest {a : Word} (text : Spells a (x :: xs) heap) :
    Spells (a + 1#64) xs heap := by
  intro i lt
  have := text (i + 1) (by rw [List.length_cons]; omega)
  have place : a + word (i + 1) = a + 1#64 + word i := by
    rw [word, word, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 i), BitVec.add_assoc]
  rwa [place] at this

/-- The first byte of a text. -/
private theorem head {a : Word} (text : Spells a (x :: xs) heap) :
    readLE heap a 1 = x.toBitVec.setWidth 64 := by
  have := text 0 (by simp)
  rw [word, BitVec.add_zero] at this
  rw [Btcd.RiscV.readByte, this]
  rfl

/-- The byte loop. -/
theorem compareBytes (code : Linked p CoreBlockRV64.image heap)
    (one : Shown p.readable 1 (e, (x :: xs).length))
    (two : Shown p.readable 1 (d, (y :: ys).length))
    (first : Spells e (x :: xs) heap) (second : Spells d (y :: ys) heap)
    (le : xs.length ≤ ys.length) (small : xs.length < 2 ^ 32)
    (u15 : u 15 = e) (u14 : u 14 = d) (u11 : u 11 = e + BitVec.ofNat 64 (xs.length + 1)) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 560#64, u, heap⟩ fun t =>
      t.mem = heap ∧ Keeps compared t.regs u ∧
      (t.pc = coreRV64ContextualCheckBlockBase + 572#64 ∧ ¬x :: xs <+: y :: ys ∨
        t.pc = coreRV64ContextualCheckBlockBase + 1218#64 ∧ x :: xs <+: y :: ys) := by
  have slice {a : Word} {x : UInt8} {xs : List UInt8}
      (h : Shown p.readable 1 (a, (x :: xs).length)) : Shown p.readable 1 (a, 1) := by
    have := shown_slice h (o := 0) (k := 1) (by rw [List.length_cons]; omega)
    rwa [BitVec.add_zero] at this
  induction xs generalizing x y ys e d u with
  | nil =>
    refine (round code (slice one) (slice two) (head first) (head second) u15 u14).mono ?_
    rintro t ⟨same, keeps, ⟨pc, ne⟩ | ⟨rfl, pc, -⟩⟩
    · exact ⟨same, keeps, .inl ⟨pc, fun yes => ne (List.cons_prefix_cons.mp yes).1⟩⟩
    · rw [ite_eq_left (show u 11 = e + 1#64 from u11)] at pc
      exact ⟨same, keeps, .inr ⟨pc, List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩⟩⟩
  | cons x' xs ih =>
    rcases ys with _ | ⟨y', ys⟩
    · exact absurd le (by simp)
    refine (round code (slice one) (slice two) (head first) (head second) u15 u14).bind ?_
    rintro ⟨_, q, _⟩ ⟨rfl, keeps, ⟨rfl, ne⟩ | ⟨rfl, pc, q15, q14, q11⟩⟩
    · exact .done ⟨rfl, keeps, .inl ⟨rfl, fun yes => ne (List.cons_prefix_cons.mp yes).1⟩⟩
    · dsimp only at pc q15 q14 q11 keeps
      rw [List.length_cons] at u11 small le
      have more : e + 1#64 + BitVec.ofNat 64 (xs.length + 1) = u 11 := by
        rw [u11, BitVec.add_assoc, Nat.add_comm (xs.length + 1) 1, BitVec.ofNat_add 1]
      have far : u 11 ≠ e + 1#64 := fun eq => by
        rw [eq] at more
        have := ofNat_zero (n := xs.length + 1) (by omega) (by
          rw [← add_sub_cancel_word (e + 1#64) (BitVec.ofNat 64 (xs.length + 1)), more,
            BitVec.sub_self])
        omega
      rw [ite_eq_right far] at pc
      subst pc
      have next {a : Word} {x y : UInt8} {xs : List UInt8}
          (h : Shown p.readable 1 (a, (x :: y :: xs).length)) :
          Shown p.readable 1 (a + 1#64, (y :: xs).length) :=
        shown_slice h (o := 1) (by simp only [List.length_cons]; omega)
      refine (ih (next one) (next two) (rest first) (rest second)
        (Nat.le_of_succ_le_succ le) (by omega) q15 q14 (q11.trans more.symm)).mono ?_
      rintro t ⟨same, more, ⟨pc, no⟩ | ⟨pc, yes⟩⟩
      · exact ⟨same, keeps_after more keeps, .inl ⟨pc, fun all =>
          no (List.cons_prefix_cons.mp all).2⟩⟩
      · exact ⟨same, keeps_after more keeps, .inr ⟨pc, List.cons_prefix_cons.mpr ⟨rfl, yes⟩⟩⟩

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
