import BtcLean.Impl.ISA.X86.SigHashesFill

/-!
  # The double hashes of newTxSigHashes on x86-64

  When an input needs the version 0 rules, newTxSigHashes hashes the first
  three hashes again. Each call of Sum256 reads one hash from the result, and
  the next block writes the new hash to the result.

  Checked claims:
  * Without such an input the function goes to the Taproot hashes.
  * Each block writes a double hash to its place and keeps the other hashes.
-/

namespace BtcLean.Impl.ISA.X86.SigHashes

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Taproot

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g link tx ptr len cap o v0 v1 : Word}
  {depth cost : Nat} {I : Word → Prop} {start : Memory} {s : State} {w w1 w2 w3 w4 w5 : Nat → Word}

/-- The words that the function keeps while it hashes again: the places of the hashes, and the
words of `bodyFields`. -/
abbrev doubleFields (link tx ptr len cap o v0 v1 : Word) : Fields :=
  [(216, 8, o + 64), (224, 8, o + 32), (232, 8, o + 160), (240, 8, o + 128)] ++
    bodyFields link tx ptr len cap o v0 v1

/-- The test of a flag byte in a register. -/
theorem flagged (v : Word) : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
    (BitVec.truncate 8 v))) == (0 : Word)) = decide (v &&& 0xff = 0) := by
  by_cases zero : v &&& 0xff = 0
  · rw [decide_eq_true zero]
    bv_decide
  rw [decide_eq_false zero]
  bv_decide

/-- The low byte of a low byte. -/
theorem lowByte (v : Word) : v &&& 0xff &&& 0xff = v &&& 0xff := by bv_decide

set_option maxHeartbeats 1000000 in
-- The proof runs a long block of machine code.
/-- Without an input for the version 0 rules the function skips the double hashes. -/
theorem skipOld (user : Canonical p)
    (code : Linked p I start (body, btcdAMD64NewTxSigHashesBody)) {known : Fields}
    (h : Filling p H sp g depth I start o (Runs (body + 728) sp g)
      ((240, 8, o + 128) :: (248, 8, o + 96) :: bodyFields link tx ptr len cap o v0 v1)
      known cost s) (r0 : s.regs 0 = o)
    (none : v0 &&& 0xff = 0) :
    CheckedArrives p s fun u =>
      Filling p H sp g depth I start o (Runs (body + 1089) sp g)
        (bodyFields link tx ptr len cap o v0 v1) known cost u ∧ u.regs 0 = o := by
  have run := h.run
  refine from_pc run.pc ?_
  have seat := h.seat
  have text := code.now seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 131) 1 = v0 &&& 0xff := seat.locals.holds (131, 1, _) (by simp)
  x86_block text
  simp only [zeroAdd, run.stack, a0]
  refine ⟨h.get user (by decide), ?_⟩
  rw [flagged, lowByte, ite_eq_left (by simpa using none)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    seat.forget (by simp) (by simp)⟩, r0⟩

set_option maxHeartbeats 1000000 in
-- The proof runs a long block of machine code.
/-- With such an input the function hashes the hash of the outpoints again. -/
theorem firstSum (user : Canonical p)
    (code : Linked p I start (body, btcdAMD64NewTxSigHashesBody)) {known : Fields}
    (h : Filling p H sp g depth I start o (Runs (body + 728) sp g)
      ((240, 8, o + 128) :: (248, 8, o + 96) :: bodyFields link tx ptr len cap o v0 v1)
      known cost s) (r0 : s.regs 0 = o) (r3 : s.regs 3 = o + 160) (deep : 8 ≤ depth)
    (old : v0 &&& 0xff ≠ 0) :
    CheckedArrives p s fun u =>
      Filling p H sp g depth I start o (Calls btcdAMD64Sha256Base (body + 797) sp g)
        (doubleFields link tx ptr len cap o v0 v1) known cost u ∧ u.regs 0 = o + 96 ∧
        u.regs 3 = 32 ∧ u.regs 1 = 32 := by
  have run := h.run
  refine from_pc run.pc ?_
  have seat := h.seat
  have text := code.now seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 131) 1 = v0 &&& 0xff := seat.locals.holds (131, 1, _) (by simp)
  x86_block text
  simp only [zeroAdd, run.stack, a0]
  refine ⟨h.get user (by decide), ?_⟩
  rw [flagged, lowByte, ite_eq_right (by simpa using old)]
  x86_block text
  sums run
  refine seatOne user seat code 232 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => (Scan.read_eight _ _ _).trans r3) fun m0 seat text => ?_
  x86_block text
  sums run
  refine seatOne user seat code 224 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => (Scan.read_eight _ _ _).trans (congrArg (· + 32) r0)) fun m0 seat text => ?_
  x86_block text
  sums run
  refine seatOne user seat code 216 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => (Scan.read_eight _ _ _).trans (congrArg (· + 64) r0)) fun m0 seat text => ?_
  have a1 : readLE m0 (sp + 248) 8 = o + 96 := seat.locals.holds (248, 8, _) (by simp)
  x86_block text
  simp only [zeroAdd, run.stack, a1]
  exact ⟨view user (o := 248) (n := 8) seat.locals.frame (by change _ ≤ 320; decide),
    below user seat.locals.frame deep, by dsimp only; decide, _, .refl,
    .asked (seat.forget (by simp) (by simp)) deep (enters% run) (by decide), rfl, rfl, rfl⟩

set_option hygiene false in
/-- Move the hash at the stack pointer through two places in the frame. -/
macro (name := moveTwice) "move_twice" : tactic =>
  `(tactic|
    (move_top 132
     move_frame 16 24 148 2 3
     move_frame 132 140 66 0 1
     move_frame 148 156 82 2 3))

set_option maxHeartbeats 1000000 in
-- The proof runs a long block of machine code.
/-- The double hash of the outpoints goes to its place, and the function hashes the hash of the
sequence numbers again. -/
theorem secondSum (user : Canonical p)
    (code : Linked p I start (body, btcdAMD64NewTxSigHashesBody))
    (h : Filling p H sp g depth I start o (Runs (body + 797) sp g)
      (quad 0 w ++ doubleFields link tx ptr len cap o v0 v1)
      (quad 160 w3 ++ quad 128 w2 ++ quad 96 w1) cost s) (deep : 8 ≤ depth) :
    CheckedArrives p s fun u =>
      Filling p H sp g depth I start o (Calls btcdAMD64Sha256Base (body + 901) sp g)
        (doubleFields link tx ptr len cap o v0 v1)
        (quad 0 w ++ (quad 160 w3 ++ quad 128 w2 ++ quad 96 w1)) cost u ∧ u.regs 0 = o + 128 ∧
        u.regs 3 = 32 ∧ u.regs 1 = 32 := by
  have run := h.run
  refine from_pc run.pc ?_
  have seat := h.seat
  have text := code.now seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  move_twice
  have a0 : readLE m0 (sp + 264) 8 = o := seat.locals.holds (264, 8, _) (by simp)
  x86_block text
  sums run
  simp only [show readLE m0 (sp + 264#64) 8 = o from a0]
  refine ⟨view user (o := 264) (n := 8) seat.locals.frame (by change _ ≤ 320; decide), ?_⟩
  to_result 66 74 0 0 1
  move_result 82 90 16 2 3
  have a1 : readLE m0 (sp + 240) 8 = o + 128 := seat.locals.holds (240, 8, _) (by simp)
  x86_block text
  simp only [zeroAdd, run.stack, a1]
  exact ⟨view user (o := 240) (n := 8) seat.locals.frame (by change _ ≤ 320; decide),
    below user seat.locals.frame deep, by dsimp only; decide, _, .refl,
    .asked (seat.forget (by simp) (by simp)) deep (enters% run) (by decide), rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
-- The proof runs a long block of machine code.
/-- The double hash of the sequence numbers goes to its place, and the function hashes the hash of
the outputs again. -/
theorem thirdSum (user : Canonical p)
    (code : Linked p I start (body, btcdAMD64NewTxSigHashesBody))
    (h : Filling p H sp g depth I start o (Runs (body + 901) sp g)
      (quad 0 w ++ doubleFields link tx ptr len cap o v0 v1)
      (quad 0 w4 ++ (quad 160 w3 ++ quad 128 w2 ++ quad 96 w1)) cost s) (deep : 8 ≤ depth) :
    CheckedArrives p s fun u =>
      Filling p H sp g depth I start o (Calls btcdAMD64Sha256Base (body + 1000) sp g)
        (doubleFields link tx ptr len cap o v0 v1)
        (quad 32 w ++ (quad 0 w4 ++ (quad 160 w3 ++ quad 128 w2 ++ quad 96 w1))) cost u ∧
        u.regs 0 = o + 160 ∧ u.regs 3 = 32 ∧ u.regs 1 = 32 := by
  have run := h.run
  refine from_pc run.pc ?_
  have seat := h.seat
  have text := code.now seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  move_twice
  have a0 : readLE m0 (sp + 224) 8 = o + 32 := seat.locals.holds (224, 8, _) (by simp)
  x86_block text
  sums run
  simp only [show readLE m0 (sp + 224#64) 8 = o + 32 from a0]
  refine ⟨view user (o := 224) (n := 8) seat.locals.frame (by change _ ≤ 320; decide), ?_⟩
  simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
  to_result 66 74 32 0 1
  move_result 82 90 48 2 3
  have a1 : readLE m0 (sp + 232) 8 = o + 160 := seat.locals.holds (232, 8, _) (by simp)
  x86_block text
  simp only [zeroAdd, run.stack, a1]
  exact ⟨view user (o := 232) (n := 8) seat.locals.frame (by change _ ≤ 320; decide),
    below user seat.locals.frame deep, by dsimp only; decide, _, .refl,
    .asked (seat.forget (by simp) (by simp)) deep (enters% run) (by decide), rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
-- The proof runs a long block of machine code.
/-- The double hash of the outputs goes to its place. -/
theorem lastDouble (user : Canonical p)
    (code : Linked p I start (body, btcdAMD64NewTxSigHashesBody))
    (h : Filling p H sp g depth I start o (Runs (body + 1000) sp g)
      (quad 0 w ++ doubleFields link tx ptr len cap o v0 v1)
      (quad 32 w5 ++ (quad 0 w4 ++ (quad 160 w3 ++ quad 128 w2 ++ quad 96 w1))) cost s) :
    CheckedArrives p s fun u =>
      Filling p H sp g depth I start o (Runs (body + 1089) sp g)
        (bodyFields link tx ptr len cap o v0 v1)
        (quad 64 w ++ (quad 32 w5 ++ (quad 0 w4 ++ (quad 160 w3 ++ quad 128 w2 ++ quad 96 w1))))
        cost u ∧ u.regs 0 = o := by
  have run := h.run
  refine from_pc run.pc ?_
  have seat := h.seat
  have text := code.now seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  move_twice
  have a0 : readLE m0 (sp + 216) 8 = o + 64 := seat.locals.holds (216, 8, _) (by simp)
  x86_block text
  sums run
  simp only [show readLE m0 (sp + 216#64) 8 = o + 64 from a0]
  refine ⟨view user (o := 216) (n := 8) seat.locals.frame (by change _ ≤ 320; decide), ?_⟩
  simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
  to_result 66 74 64 0 1
  move_result 82 90 80 2 3
  have a1 : readLE m0 (sp + 264) 8 = o := seat.locals.holds (264, 8, _) (by simp)
  x86_block text 1089
  simp only [zeroAdd, run.stack, a1]
  exact ⟨view user (o := 264) (n := 8) seat.locals.frame (by change _ ≤ 320; decide),
    by dsimp only; decide, _, .refl, ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    seat.forget (by simp) (by simp)⟩, rfl⟩

end BtcLean.Impl.ISA.X86.SigHashes
