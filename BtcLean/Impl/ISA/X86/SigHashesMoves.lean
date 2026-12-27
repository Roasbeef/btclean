import BtcLean.Impl.ISA.X86.SigHashesFill

/-!
  # The moves of the hashes to the result of newTxSigHashes on x86-64

  After each call newTxSigHashes moves the 32 bytes of the hash from its stack
  pointer to a temporary area and from there to the result. Then it sets the
  arguments of the next call.

  Checked claims:
  * Each block writes the hash to its place in the result and keeps the other
    hashes.
  * Each block sets the argument registers of the call that follows it.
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
  {depth cost : Nat} {I : Word → Prop} {start : Memory} {s : State} {w w1 w2 w3 : Nat → Word}

set_option maxHeartbeats 1000000 in
-- The proof runs a long block of machine code.
/-- The hash of the outpoints goes to its place, and the function asks for the
hash of the sequence numbers. -/
theorem movePrevs (user : Canonical p)
    (code : Linked p I start (body, btcdAMD64NewTxSigHashesBody))
    (h : Filling p H sp g depth I start o (Runs (body + 506) sp g)
      (quad 0 w ++ bodyFields link tx ptr len cap o v0 v1) [] cost s) (deep : 8 ≤ depth) :
    CheckedArrives p s fun u =>
      Filling p H sp g depth I start o (Calls btcdAMD64HashSequenceBase (body + 586) sp g)
        ((248, 8, o + 96) :: bodyFields link tx ptr len cap o v0 v1) (quad 96 w) cost u ∧
        u.regs 0 = tx := by
  have run := h.run
  refine from_pc run.pc ?_
  have seat := h.seat
  have text := code.now seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 264) 8 = o := h.know (264, 8, _) (by simp)
  x86_block text
  simp only [zeroAdd, run.stack, a0]
  refine ⟨h.get user (by decide), seatOne user seat code 248 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_⟩
  move_top 132
  move_frame 16 24 148 2 3
  move_result 132 140 96 0 1
  move_result 148 156 112 2 3
  have a1 : readLE m0 (sp + 288) 8 = tx := seat.locals.holds (288, 8, _) (by simp)
  x86_block text
  simp only [zeroAdd, run.stack, a1]
  exact ⟨view user (o := 288) (n := 8) seat.locals.frame (by change _ ≤ 320; decide),
    below user seat.locals.frame deep, by dsimp only; decide, _, .refl,
    .asked (seat.forget (by simp) (by simp)) deep (enters% run) (by decide), rfl⟩

set_option maxHeartbeats 1000000 in
-- The proof runs a long block of machine code.
/-- The hash of the sequence numbers goes to its place, and the function asks
for the hash of the outputs. -/
theorem moveSeqs (user : Canonical p)
    (code : Linked p I start (body, btcdAMD64NewTxSigHashesBody))
    (h : Filling p H sp g depth I start o (Runs (body + 586) sp g)
      (quad 0 w ++ (248, 8, o + 96) :: bodyFields link tx ptr len cap o v0 v1) (quad 96 w1) cost s)
    (deep : 8 ≤ depth) :
    CheckedArrives p s fun u =>
      Filling p H sp g depth I start o (Calls btcdAMD64HashOutputsBase (body + 666) sp g)
        ((240, 8, o + 128) :: (248, 8, o + 96) :: bodyFields link tx ptr len cap o v0 v1)
        (quad 128 w ++ quad 96 w1) cost u ∧ u.regs 0 = tx := by
  have run := h.run
  refine from_pc run.pc ?_
  have seat := h.seat
  have text := code.now seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  move_top 132
  move_frame 16 24 148 2 3
  have a0 : readLE m0 (sp + 264) 8 = o := seat.locals.holds (264, 8, _) (by simp)
  x86_block text
  simp only [zeroAdd, run.stack, a0]
  rw [show o - -128 = o + 128 from sub_neg_eq_add _ _]
  refine ⟨view user (o := 264) (n := 8) seat.locals.frame (by change _ ≤ 320; decide),
    seatOne user seat code 240 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_⟩
  move_result 132 140 128 0 1
  move_result 148 156 144 2 3
  have a1 : readLE m0 (sp + 288) 8 = tx := seat.locals.holds (288, 8, _) (by simp)
  x86_block text
  simp only [zeroAdd, run.stack, a1]
  exact ⟨view user (o := 288) (n := 8) seat.locals.frame (by change _ ≤ 320; decide),
    below user seat.locals.frame deep, by dsimp only; decide, _, .refl,
    .asked (seat.forget (by simp) (by simp)) deep (enters% run) (by decide), rfl⟩

set_option maxHeartbeats 1000000 in
-- The proof runs a long block of machine code.
/-- The hash of the outputs goes to its place. -/
theorem moveOuts (user : Canonical p)
    (code : Linked p I start (body, btcdAMD64NewTxSigHashesBody))
    (h : Filling p H sp g depth I start o (Runs (body + 666) sp g)
      (quad 0 w ++ (240, 8, o + 128) :: (248, 8, o + 96) :: bodyFields link tx ptr len cap o v0 v1)
      (quad 128 w2 ++ quad 96 w1) cost s) :
    CheckedArrives p s fun u =>
      Filling p H sp g depth I start o (Runs (body + 728) sp g)
        ((240, 8, o + 128) :: (248, 8, o + 96) :: bodyFields link tx ptr len cap o v0 v1)
        (quad 160 w ++ quad 128 w2 ++ quad 96 w1) cost u ∧ u.regs 0 = o ∧
        u.regs 3 = o + 160 := by
  have run := h.run
  refine from_pc run.pc ?_
  have seat := h.seat
  have text := code.now seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  move_top 132
  move_frame 16 24 148 2 3
  have a0 : readLE m0 (sp + 264) 8 = o := seat.locals.holds (264, 8, _) (by simp)
  x86_block text
  sums run
  simp only [show readLE m0 (sp + 264#64) 8 = o from a0]
  refine ⟨view user (o := 264) (n := 8) seat.locals.frame (by change _ ≤ 320; decide), ?_⟩
  to_result 132 140 160 0 1
  x86_block text 728
  sums run
  to_result 148 156 176 2 3
  exact ⟨by dsimp only; decide, _, .refl, ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    seat.forget (by simp) (by simp)⟩, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.SigHashes
