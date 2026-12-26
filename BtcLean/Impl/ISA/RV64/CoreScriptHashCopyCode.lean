import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.RV64.CoreEvalDone
import BtcLean.Impl.ISA.RV64.CoreEvalPopCode
import BtcLean.Impl.ISA.RV64.CoreScriptHashPieces
import BtcLean.Impl.ISA.RV64.CoreScriptHashSite

/-!
  # The copy of the script stack on RV64

  Under the P2SH rule VerifyScript copies the stack that the unlocking
  script has left. This module runs the code around the storage calls.

  Checked claims:
  * Every piece of the copy loop has the expected registers and stores.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Linked Regs)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {R : VerifyCall} {r : Nat → Word}
  {out new src dst stop q a : Word} {n l : Nat}

/-- Read variables that a step has just written. -/
local macro "copy_cells" : tactic => `(tactic| (
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  rv_norm [and_self]))

/-- The registers in the loop: the old header, the new header and the end of
the old headers. -/
def VerifyCall.copying (R : VerifyCall) (src dst stop : Word) : List (Nat × Word) :=
  R.main ++ [(22, src), (21, dst), (27, stop)]

/-- The registers of the loop one by one. -/
theorem copyRegs (h : Regs (R.copying src dst stop) r) :
    r 2 = R.sp ∧ r 22 = src ∧ r 21 = dst ∧ r 27 = stop := by
  refine ⟨(mainRegs (headRegs h)).1, h (22, src) ?_, h (21, dst) ?_, h (27, stop) ?_⟩ <;>
    simp [VerifyCall.copying]

/-- Show that a chain of stores changes only the listed slots. -/
local macro "copy_spots" : tactic => `(tactic| (
  repeat first
    | with_reducible exact Changes.refl
    | with_reducible refine X86.StackReads.spot ?_ _ (by decide)
    | with_reducible refine X86.StackReads.spotTop ?_ (by decide)))

/-- Show that a step keeps the registers of the loop. -/
local macro "copy_kept" : tactic => `(tactic| simp [VerifyCall.copying, VerifyCall.main,
  VerifyCall.early, VerifyCall.held, VerifyCall.live, put_apply])

/-- The registers of the loop are kept by every callee. -/
theorem copyOwn : ∀ v ∈ R.copying src dst stop, v.1 ∈ CoreSha.saved ∨ v = (2, R.sp) := by
  simp [VerifyCall.copying, VerifyCall.main, VerifyCall.early, VerifyCall.held, VerifyCall.live,
    CoreSha.saved]

/-- The registers of the loop do not depend on register 15. -/
theorem copyPut (h : Regs (R.copying src dst stop) r) :
    Regs (R.copying src dst stop) (put r 15 q) := keepRegs h (by copy_kept)

/-- The first call has failed. -/
theorem firstFailed (linked : Linked p m) (hold : Regs R.main r) (value : r 10 = 0) :
    CheckedArrives p ⟨verifyEntry + 224, r, m⟩ fun t =>
      t.pc = verifyEntry + 424 ∧ Regs R.main t.regs ∧ t.regs 21 = 0 ∧ t.mem = m := by
  refine enterPiece .start 224 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [value, beq_self_eq_true]
  exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by rv_kept), rfl, rfl⟩

/-- The first call has succeeded. The size of the headers is found, and the
outer block of the copy is requested. -/
theorem firstPassed (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs R.main r) (value : r 10 = 1) (on : R.flags &&& 1#64 = 1)
    (first : readLE m (R.sp + 56#64) 8 = out)
    (last : readLE m (R.sp + 64#64) 8 = out + word (24 * n)) (small : n ≤ 8000512) :
    CheckedArrives p ⟨verifyEntry + 224, r, m⟩ fun t =>
      Regs (R.main ++ [(22, out), (27, out + word (24 * n))]) t.regs ∧
      Changes (spots R.sp [(0#64, 16)]) m t.mem ∧
      Cells t.mem R.sp [(0#64, 8, word (24 * n)), (8#64, 8, 1)] ∧
      if n = 0 then t.pc = verifyEntry + 252 ∧ t.regs 15 = 0
      else t.pc = (HeapService.new).base ∧ t.regs 1 = verifyEntry + 748 ∧
        t.regs 10 = word (24 * n) := by
  have whole := linked
  obtain ⟨r2, -, -, -, -, -, -, -, r9, -⟩ := mainRegs hold
  refine enterPiece .start 224 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  have off : BitVec.signExtend 64 1#12 = 1#64 := by decide
  have some : (1#64 == 0#64) = false := by decide
  have one : r 10 = 1#64 := value
  have on' : R.flags &&& 1#64 = 1#64 := on
  rv_steps 4 code ex room [one, r2, r9, on', off, some, first, last, X86.Counts.distance]
  by_cases none : n = 0
  · have same : (out + word (24 * n) == out) = true := by simp [none, word]
    rv_steps 1 code ex room [same, bne, Bool.not_true, Bool.false_eq_true, ↓reduceIte] 252
    exact ⟨_, .refl, joinRegs (keepRegs hold (by rv_kept)) (by simp [Regs, put_apply]),
      by rv_spots, by copy_cells,
        Eq.mpr (ite_eq_left none) ⟨by change Piece.start.base + 252#64 = _; decide, rfl⟩⟩
  · have other : (out + word (24 * n) == out) = false := X86.Counts.differ out (by omega) (by omega)
    rv_steps 1 code ex room [other, bne, Bool.not_false, ↓reduceIte]
    refine enterPiece .tests 118 (whole.changes (rs := spots R.sp [(0#64, 16)]) (by copy_spots)
      (List.forall_mem_singleton.mpr (room.own 0#64 16 (by decide)))) (by decide)
      fun code ex => ?_
    simp only [Piece.image] at code ex
    have big : (18446744073709551601#64 >>> 1).toNat = 9223372036854775800 := by decide
    have fits : decide (9223372036854775800 < 24 * n) = false := decide_eq_false (by omega)
    rv_steps 1 code ex room [big, fits, X86.Counts.value (show 24 * n < 2 ^ 64 by omega),
      Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex room [X86.Counts.distance]
    exact ⟨_, .refl, joinRegs (keepRegs hold (by rv_kept)) (by simp [Regs, put_apply]),
      by rv_spots, by copy_cells, Eq.mpr (ite_eq_right none)
        ⟨by dsimp only [HeapService.base]; decide, rfl, rfl⟩⟩

/-- An empty stack needs no copy. -/
theorem copyEmpty (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs R.main r) (zero : r 15 = 0) :
    CheckedArrives p ⟨verifyEntry + 252, r, m⟩ fun t =>
      t.pc = verifyEntry + 254 ∧ Regs R.main t.regs ∧
      t.mem = storeLE 8 m (R.sp + 88#64) 0 := by
  have r2 := (mainRegs hold).1
  refine enterPiece .start 252 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, zero] 254
  exact ⟨_, .refl, by change Piece.start.base + 254#64 = _; decide, hold, rfl⟩

/-- The outer block is there. -/
theorem copyOpen (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.main ++ [(22, out), (27, out + word n)]) r) (pos : 0 < n)
    (small : n ≤ 57344) :
    CheckedArrives p ⟨verifyEntry + 748, r, m⟩ fun t =>
      t.pc = verifyEntry + 834 ∧ Regs (R.copying out (r 10) (out + word n)) t.regs ∧
      t.mem = storeLE 8 m (R.sp + 16#64) (r 10) := by
  have r2 := (mainRegs (headRegs hold)).1
  have r22 : r 22 = out := hold (22, out) (by simp)
  have r27 : r 27 = out + word n := hold (27, _) (by simp)
  have other : (out + word n == out) = false := X86.Counts.differ out pos (by omega)
  refine enterPiece .tests 138 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 2 code ex room [r2, r22, r27, other, bne, Bool.not_false, ↓reduceIte]
  exact ⟨_, .refl, by dsimp only; decide, joinRegs (keepRegs (headRegs hold) (by rv_kept))
    (by simp [Regs, put_apply, r22, r27]), rfl⟩

/-- Stores that fill a header. -/
private theorem header (m : Memory) (dst x y z : Word) : Changes [(dst, 24)] m
    (storeLE 8 (storeLE 8 (storeLE 8 m dst x) (dst + 8#64) y) (dst + 16#64) z) := by
  have : Changes (spots dst [(0#64, 24)]) m
      (storeLE 8 (storeLE 8 (storeLE 8 m dst x) (dst + 8#64) y) (dst + 16#64) z) := by
    copy_spots
  simpa [spots] using this

/-- The next element is measured and its new header is cleared. -/
theorem copyHead (linked : Linked p m) (hold : Regs (R.copying src dst stop) r)
    (read : Span p.readable src 24) (srcEven : src.toNat % 8 = 0)
    (write : Span p.writable dst 24) (dstEven : dst.toNat % 8 = 0)
    (first : readLE m src 8 = a) (last : readLE m (src + 8#64) 8 = a + word l)
    (small : l ≤ 520) :
    CheckedArrives p ⟨verifyEntry + 834, r, m⟩ fun t =>
      Regs (R.copying src dst stop) t.regs ∧ t.regs 25 = word l ∧ Changes [(dst, 24)] m t.mem ∧
      if l = 0 then t.pc = verifyEntry + 774 ∧ t.regs 15 = 0
      else t.pc = (HeapService.new).base ∧ t.regs 1 = verifyEntry + 772 ∧ t.regs 10 = word l := by
  obtain ⟨r2, r22, r21, r27⟩ := copyRegs hold
  have s8 := field_access read srcEven 8#64 8 (by decide) (by decide)
  have s0 := first_access read srcEven 8 (by decide) (by decide)
  have d8 := field_access write dstEven 8#64 8 (by decide) (by decide)
  have d16 := field_access write dstEven 16#64 8 (by decide) (by decide)
  have d0 := first_access write dstEven 8 (by decide) (by decide)
  have built := header m dst 0#64 0#64 0#64
  refine enterPiece .tests 224 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 3 code ex linked [r22, r21, first, last, X86.Counts.distance]
  by_cases none : l = 0
  · have same : (a + word l == a) = true := by simp [none, word]
    rv_steps 2 code ex linked [same, X86.Counts.distance, bne, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    exact ⟨_, .refl, keepRegs hold (by copy_kept), rfl, built,
      Eq.mpr (ite_eq_left none) ⟨by dsimp only; decide, rfl⟩⟩
  · have other : (a + word l == a) = false :=
      X86.Counts.differ a (Nat.pos_of_ne_zero none) (by omega)
    rv_steps 1 code ex linked [other, bne, Bool.not_false, ↓reduceIte]
    rv_steps 2 code ex linked [CoreEval.signedMinus (n := l) (by omega), X86.Counts.distance]
    exact ⟨_, .refl, keepRegs hold (by copy_kept), rfl, built,
      Eq.mpr (ite_eq_right none) ⟨by dsimp only [HeapService.base]; decide, rfl, rfl⟩⟩

/-- The block of the element has been allocated. -/
theorem copyGranted (linked : Linked p m) :
    CheckedArrives p ⟨verifyEntry + 772, r, m⟩ fun t =>
      t = ⟨verifyEntry + 774, put r 15 (r 10), m⟩ := by
  refine enterPiece .tests 162 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [] 164
  exact ⟨_, .refl, rfl⟩

/-- The new header describes an empty vector in the new block. -/
theorem copyFill (linked : Linked p m) (hold : Regs (R.copying src dst stop) r)
    (at_ : r 15 = q) (size : r 25 = word l) (write : Span p.writable dst 24)
    (even : dst.toNat % 8 = 0) :
    CheckedArrives p ⟨verifyEntry + 774, r, m⟩ fun t =>
      t.pc = verifyEntry + 788 ∧ Regs (R.copying src dst stop) t.regs ∧ t.regs 15 = q ∧
      Changes [(dst, 24)] m t.mem ∧ readLE t.mem dst 8 = q ∧
      readLE t.mem (dst + 8#64) 8 = q ∧ readLE t.mem (dst + 16#64) 8 = q + word l := by
  obtain ⟨-, -, r21, -⟩ := copyRegs hold
  have d8 := field_access write even 8#64 8 (by decide) (by decide)
  have d16 := field_access write even 16#64 8 (by decide) (by decide)
  have d0 := first_access write even 8 (by decide) (by decide)
  refine enterPiece .tests 164 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 3 code ex linked [r21, at_, size] 178
  refine ⟨_, .refl, by dsimp only; decide, keepRegs hold (by copy_kept), at_, header m dst _ _ _,
    ?_⟩
  rv_norm [and_self]
  exact ⟨trivial, trivial, BitVec.add_comm _ _⟩

/-- The bytes of the element are copied. A single byte needs no call. -/
theorem copyBytes (linked : Linked p m) (hold : Regs (R.copying src dst stop) r)
    (at_ : r 15 = q) (read : Span p.readable src 24) (even : src.toNat % 8 = 0)
    (first : readLE m src 8 = a) (last : readLE m (src + 8#64) 8 = a + word l) (small : l ≤ 520)
    (can : Span p.readable a l) (own : Span p.writable q l) :
    CheckedArrives p ⟨verifyEntry + 788, r, m⟩ fun t =>
      Regs (R.copying src dst stop) t.regs ∧ t.regs 25 = word l ∧
      if l ≤ 1 then t.pc = verifyEntry + 820 ∧ t.regs 15 = q ∧
        t.mem = if l = 1 then storeLE 1 m q (readLE m a 1) else m
      else t.pc = (HeapService.move).base ∧ t.regs 1 = verifyEntry + 818 ∧ t.regs 10 = q ∧
        t.regs 11 = a ∧ t.regs 12 = word l ∧ t.mem = m := by
  obtain ⟨-, r22, -, -⟩ := copyRegs hold
  have s8 := field_access read even 8#64 8 (by decide) (by decide)
  have s0 := first_access read even 8 (by decide) (by decide)
  have cond : decide ((word l).toInt ≤ (1#64).toInt) = decide (l ≤ 1) := by
    refine decide_eq_decide.mpr ?_
    rw [← Int.not_lt, CoreEval.signedOver (n := l) (k := 1) (by omega) (by omega), Nat.not_lt]
  refine enterPiece .tests 178 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r22, at_, first, last, X86.Counts.distance, cond]
  by_cases few : l ≤ 1
  · simp only [few, decide_true, ↓reduceIte]
    by_cases one : l = 1
    · subst one
      have r0 : DataAccess p.readable a 1 := ⟨Nat.mod_one _, can⟩
      have w0 : DataAccess p.writable q 1 := ⟨Nat.mod_one _, own⟩
      rv_steps 3 code ex linked [at_, bne, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      exact ⟨_, .refl, keepRegs hold (by copy_kept), rfl, by dsimp only; decide, at_, rfl⟩
    · obtain rfl : l = 0 := by omega
      have test : (word 0 == 1#64) = false := by decide
      rv_steps 1 code ex linked [test, bne, Bool.not_false, ↓reduceIte]
      exact ⟨_, .refl, keepRegs hold (by copy_kept), rfl, by dsimp only; decide, at_, rfl⟩
  · simp only [few, decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex linked [at_]
    exact ⟨_, .refl, keepRegs hold (by copy_kept), rfl, by dsimp only [HeapService.base]; decide,
      rfl, rfl, rfl, rfl, rfl⟩

/-- After memmove the start of the block is in its register again. -/
theorem copyMoved (linked : Linked p m) :
    CheckedArrives p ⟨verifyEntry + 818, r, m⟩ fun t =>
      t = ⟨verifyEntry + 820, put r 15 (r 10), m⟩ := by
  refine enterPiece .tests 208 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [] 210
  exact ⟨_, .refl, rfl⟩

/-- The header is closed and the loop goes on or ends. -/
theorem copyNext (linked : Linked p m) (hold : Regs (R.copying src dst stop) r) (at_ : r 15 = q)
    (size : r 25 = word l) (write : Span p.writable dst 24) (even : dst.toNat % 8 = 0) :
    CheckedArrives p ⟨verifyEntry + 820, r, m⟩ fun t =>
      t.pc = verifyEntry + (if stop = src + 24#64 then 956 else 834) ∧
      Regs (R.copying (src + 24#64) (dst + 24#64) stop) t.regs ∧
      t.mem = storeLE 8 m (dst + 8#64) (q + word l) := by
  obtain ⟨-, r22, r21, r27⟩ := copyRegs hold
  have d8 := field_access write even 8#64 8 (by decide) (by decide)
  refine enterPiece .tests 210 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 2 code ex linked [r22, r21, r27, at_, size]
  have regs : Regs (R.copying (src + 24#64) (dst + 24#64) stop) (put (put (put r 15
      (q + word l)) 22 (src + 24#64)) 21 (dst + 24#64)) :=
    joinRegs (keepRegs (headRegs hold) (by rv_kept)) (by simp [Regs, put_apply, r27])
  by_cases ends : stop = src + 24#64
  · simp only [ends, beq_self_eq_true, ↓reduceIte]
    exact ⟨_, .refl, by dsimp only; decide, ends ▸ regs, rfl⟩
  · have test : (stop == src + 24#64) = false := beq_eq_false_iff_ne.mpr ends
    simp only [test, ends, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, .refl, by dsimp only; decide, regs, rfl⟩

/-- The copy gets its header. -/
theorem copyDone (linked : Linked p m) (room : Room p 68496 720 0 R.sp) (hold : Regs R.main r)
    (outer : readLE m (R.sp + 16#64) 8 = new) (size : readLE m (R.sp + 0#64) 8 = a) :
    CheckedArrives p ⟨verifyEntry + 956, r, m⟩ fun t =>
      t.pc = verifyEntry + 254 ∧ Regs R.main t.regs ∧ Changes (spots R.sp [(80#64, 24)]) m t.mem ∧
      Cells t.mem R.sp [(80#64, 8, new), (88#64, 8, new + a), (96#64, 8, new + a)] := by
  have r2 := (mainRegs hold).1
  rw [BitVec.add_zero] at size
  refine enterPiece .tests 346 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 4 code ex room [r2, outer, size]
  refine ⟨_, .refl, by dsimp only; decide, keepRegs hold (by rv_kept), by rv_spots, ?_⟩
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  rv_norm [and_self]
  exact ⟨trivial, BitVec.add_comm _ _⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash
