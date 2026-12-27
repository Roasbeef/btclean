import BtcLean.Impl.ISA.RV64.CoreExecuteEnterCode

/-!
  # The copy of one row on RV64

  ExecuteWitnessScript copies each witness item into a vector of its own.
  An empty item gets no block and a single byte is copied without a call.

  Checked claims:
  * Every part of the copy loop has the expected registers and stores.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs)
open CoreScriptHash (keepRegs joinRegs headRegs)
open CoreSpend hiding Linked
open Execute
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {C : ExecuteCall} {r : Nat → Word}
  {src dst stop q a new : Word} {l n : Nat}

/-- Show that a chain of stores changes only the listed slots. -/
local macro "row_spots" : tactic => `(tactic| (
  repeat first
    | with_reducible exact Changes.refl
    | with_reducible refine X86.StackReads.spot ?_ _ (by decide)
    | with_reducible refine X86.StackReads.spotTop ?_ (by decide)))

/-- Stores that fill a header. -/
private theorem header (m : Memory) (dst x y z : Word) : Changes [(dst, 24)] m
    (storeLE 8 (storeLE 8 (storeLE 8 m dst x) (dst + 8#64) y) (dst + 16#64) z) := by
  have : Changes (spots dst [(0#64, 24)]) m
      (storeLE 8 (storeLE 8 (storeLE 8 m dst x) (dst + 8#64) y) (dst + 16#64) z) := by
    row_spots
  simpa [spots] using this

/-- The header at `dst` describes a block of `l` bytes at `q` that has no
contents yet. -/
def Fresh (m : Memory) (dst q : Word) (l : Nat) : Prop :=
  readLE m dst 8 = q ∧ readLE m (dst + 8#64) 8 = q ∧ readLE m (dst + 16#64) 8 = q + word l

/-- The outer block is there. -/
theorem executeOpen (linked : Linked p m) (room : Room p 67520 176 0 C.sp)
    (hold : Regs (C.main ++ [(9, src), (20, src + word (24 * n)), (8, word (24 * n))]) r)
    (some : n ≠ 0) (few : n ≤ 4000000) :
    CheckedArrives p ⟨executeEntry + 98, r, m⟩ fun t =>
      t.pc = executeEntry + 180 ∧ Regs (C.copying src (r 10) (src + word (24 * n))) t.regs ∧
      Changes (spots C.sp [(32#64, 8), (48#64, 8)]) m t.mem ∧
      Cells t.mem C.sp [(32#64, 8, r 10), (48#64, 8, r 10 + word (24 * n))] := by
  have r2 := (executeRegs (headRegs hold)).1
  have r9 : r 9 = src := hold (9, _) (by simp)
  have r20 : r 20 = src + word (24 * n) := hold (20, _) (by simp)
  have r8 : r 8 = word (24 * n) := hold (8, word (24 * n)) (by simp)
  have other : (src + word (24 * n) == src) = false :=
    X86.Counts.differ src (by omega) (by omega)
  refine enterPiece .start 98 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 3 code ex room [r2, r9, r20, r8, other, Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 code ex room [] 180
  refine ⟨_, .refl, by dsimp only; decide, joinRegs (keepRegs (headRegs hold) (by ews_kept))
    (by simp [Regs, put_apply, r9, r20]), by rv_spots, ?_⟩
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  rv_norm [and_self]

/-- The next item is measured and its new header is cleared. -/
theorem rowHead (linked : Linked p m) (hold : Regs (C.copying src dst stop) r)
    (read : Span p.readable src 24) (srcEven : src.toNat % 8 = 0)
    (write : Span p.writable dst 24) (dstEven : dst.toNat % 8 = 0)
    (first : readLE m src 8 = a) (last : readLE m (src + 8#64) 8 = a + word l)
    (small : l ≤ 4000000) :
    CheckedArrives p ⟨executeEntry + 180, r, m⟩ fun t =>
      Regs (C.copying src dst stop) t.regs ∧ Changes [(dst, 24)] m t.mem ∧
      t.regs 18 = word l ∧
      if l = 0 then t.pc = executeEntry + 208 ∧ t.regs 26 = 0 ∧ Fresh t.mem dst 0 0
      else t.pc = (HeapService.new).base ∧ t.regs 1 = executeEntry + 132 ∧ t.regs 10 = word l := by
  obtain ⟨r2, r9, r8, r20, r23⟩ := copyingRegs hold
  have s8 := field_access read srcEven 8#64 8 (by decide) (by decide)
  have s0 := first_access read srcEven 8 (by decide) (by decide)
  have d8 := field_access write dstEven 8#64 8 (by decide) (by decide)
  have d16 := field_access write dstEven 16#64 8 (by decide) (by decide)
  have d0 := first_access write dstEven 8 (by decide) (by decide)
  have built := header m dst 0#64 0#64 0#64
  refine enterPiece .start 180 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 3 code ex linked [r9, r8, first, last, X86.Counts.distance]
  by_cases none : l = 0
  · have same : (a + word l == a) = true := by simp [none, word]
    rv_steps 1 code ex linked [same, bne, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex linked [] 208
    refine ⟨_, .refl, keepRegs hold (by ews_kept), built, by simp [put_apply, none, word],
      Eq.mpr (ite_eq_left none) ⟨by dsimp only; decide, rfl, ?_⟩⟩
    unfold Fresh
    rv_norm [and_self]
  · have other : (a + word l == a) = false :=
      X86.Counts.differ a (Nat.pos_of_ne_zero none) (by omega)
    rv_steps 1 code ex linked [other, bne, Bool.not_false, ↓reduceIte]
    rv_steps 2 code ex linked [CoreEval.signedMinus (n := l) (by omega), X86.Counts.distance]
    exact ⟨_, .refl, keepRegs hold (by ews_kept), built, rfl,
      Eq.mpr (ite_eq_right none) ⟨by dsimp only [HeapService.base]; decide, rfl, rfl⟩⟩

/-- The block of the item has been allocated. A single byte is copied at
once. -/
theorem rowGranted (linked : Linked p m) (hold : Regs (C.copying src dst stop) r)
    (at_ : r 10 = q) (size : r 18 = word l)
    (read : Span p.readable src 24) (srcEven : src.toNat % 8 = 0)
    (write : Span p.writable dst 24) (dstEven : dst.toNat % 8 = 0)
    (first : readLE m src 8 = a) (last : readLE m (src + 8#64) 8 = a + word l)
    (small : l ≤ 4000000) (can : Span p.readable a l) (own : Span p.writable q l) (some : l ≠ 0) :
    CheckedArrives p ⟨executeEntry + 132, r, m⟩ fun t =>
      Regs (C.copying src dst stop) t.regs ∧ t.regs 26 = q ∧ t.regs 18 = word l ∧
      ∃ heap, Changes [(dst, 24)] m heap ∧ Fresh heap dst q l ∧
        if l = 1 then t.pc = executeEntry + 166 ∧ t.mem = storeLE 1 heap q (readLE heap a 1)
        else t.pc = (HeapService.move).base ∧ t.regs 1 = executeEntry + 166 ∧ t.regs 10 = q ∧
          t.regs 11 = a ∧ t.regs 12 = word l ∧ t.mem = heap := by
  obtain ⟨r2, r9, r8, r20, r23⟩ := copyingRegs hold
  have s8 := field_access read srcEven 8#64 8 (by decide) (by decide)
  have s0 := first_access read srcEven 8 (by decide) (by decide)
  have d8 := field_access write dstEven 8#64 8 (by decide) (by decide)
  have d16 := field_access write dstEven 16#64 8 (by decide) (by decide)
  have d0 := first_access write dstEven 8 (by decide) (by decide)
  have whole := linked
  have cond : decide ((word l).toInt ≤ (1#64).toInt) = decide (l ≤ 1) := by
    refine decide_eq_decide.mpr ?_
    rw [← Int.not_lt, CoreEval.signedOver (n := l) (k := 1) (by omega) (by omega), Nat.not_lt]
  refine enterPiece .start 132 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 4 code ex linked [r9, r8, at_, size, r23, first, last, X86.Counts.distance, cond]
  have full : Fresh (storeLE 8 (storeLE 8 (storeLE 8 m dst q) (dst + 8#64) q) (dst + 16#64)
      (q + word l)) dst q l := by
    unfold Fresh
    rv_norm [and_self]
  by_cases one : l = 1
  · subst one
    have r0 : DataAccess p.readable a 1 := ⟨Nat.mod_one _, can⟩
    have w0 : DataAccess p.writable q 1 := ⟨Nat.mod_one _, own⟩
    simp only [le_refl, decide_true, ↓reduceIte]
    refine enterPiece .call 72 (whole.changes (header m dst _ _ _)
      (List.forall_mem_singleton.mpr write)) (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 3 code ex linked [size, at_, r23, bne, beq_self_eq_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, .refl, keepRegs hold (by ews_kept), rfl, rfl, _, header m dst _ _ _, full,
      by dsimp only; decide, rfl⟩
  · have many : decide (l ≤ 1) = false := decide_eq_false (by omega)
    simp only [many, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex linked [at_]
    exact ⟨_, .refl, keepRegs hold (by ews_kept), rfl, rfl, _, header m dst _ _ _, full,
      Eq.mpr (ite_eq_right one) ⟨by dsimp only [HeapService.base]; decide, rfl, at_, rfl, rfl,
        rfl⟩⟩

/-- The header is closed and the loop goes on or ends. An empty item has its
own copy of this code. -/
theorem rowNext (linked : Linked p m) (hold : Regs (C.copying src dst stop) r) (at_ : r 26 = q)
    (size : r 18 = word l) (write : Span p.writable dst 24) (even : dst.toNat % 8 = 0)
    (start : Nat) (which : start = 166 ∨ start = 208) :
    CheckedArrives p ⟨executeEntry + BitVec.ofNat 64 start, r, m⟩ fun t =>
      t.pc = executeEntry + (if stop = src + 24#64 then 222 else 180) ∧
      Regs (C.copying (src + 24#64) (dst + 24#64) stop) t.regs ∧
      t.mem = storeLE 8 m (dst + 8#64) (q + word l) := by
  obtain ⟨r2, r9, r8, r20, r23⟩ := copyingRegs hold
  have d8 := field_access write even 8#64 8 (by decide) (by decide)
  rcases which with rfl | rfl
  · refine enterPiece .start 166 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 2 code ex linked [r9, r8, at_, size, r20]
    have regs : Regs (C.copying (src + 24#64) (dst + 24#64) stop) (put (put (put r 15
        (q + word l)) 9 (src + 24#64)) 8 (dst + 24#64)) :=
      joinRegs (keepRegs (headRegs hold) (by ews_kept)) (by simp [Regs, put_apply, r20, r23])
    by_cases ends : stop = src + 24#64
    · simp only [ends, beq_self_eq_true, ↓reduceIte]
      exact ⟨_, .refl, by dsimp only; decide, ends ▸ regs, rfl⟩
    · have test : (stop == src + 24#64) = false := beq_eq_false_iff_ne.mpr ends
      simp only [test, ends, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, .refl, by dsimp only; decide, regs, rfl⟩
  · refine enterPiece .start 208 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 2 code ex linked [r9, r8, at_, size, r20, bne]
    have regs : Regs (C.copying (src + 24#64) (dst + 24#64) stop) (put (put (put r 15
        (q + word l)) 9 (src + 24#64)) 8 (dst + 24#64)) :=
      joinRegs (keepRegs (headRegs hold) (by ews_kept)) (by simp [Regs, put_apply, r20, r23])
    by_cases ends : stop = src + 24#64
    · simp only [ends, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, .refl, by dsimp only; decide, ends ▸ regs, rfl⟩
    · have test : (stop == src + 24#64) = false := beq_eq_false_iff_ne.mpr ends
      simp only [test, ends, Bool.not_false, ↓reduceIte]
      exact ⟨_, .refl, by dsimp only; decide, regs, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreWitness
