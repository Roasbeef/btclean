import BtcLean.Impl.ISA.SpentTable
import BtcLean.Impl.ISA.X86.SigHashesDouble

/-!
  # The Taproot hashes of newTxSigHashes on x86-64

  When an input needs the Taproot rules, newTxSigHashes also hashes the spent
  amounts and the spent scripts. First it checks that the caller passed one
  spent output for each input. Then the function returns the result.

  Checked claims:
  * Without such an input the function returns the result.
  * The check passes for a complete table of outputs.
  * The last blocks write the two hashes to their places.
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
  {depth cost k : Nat} {I : Word → Prop} {start : Memory} {s : State} {w w1 : Nat → Word}
  {known : Fields}

set_option maxHeartbeats 1000000 in
-- The proof runs a long block of machine code.
/-- Without a Taproot input the function goes to its return. -/
theorem skipExtra (user : Canonical p)
    (code : Linked p I start (body, btcdAMD64NewTxSigHashesBody))
    (h : Filling p H sp g depth I start o (Runs (body + 1089) sp g)
      (bodyFields link tx ptr len cap o v0 v1) known cost s) (r0 : s.regs 0 = o)
    (none : v1 &&& 0xff = 0) :
    CheckedArrives p s fun u =>
      Filling p H sp g depth I start o (Runs (body + 1138) sp g)
        (bodyFields link tx ptr len cap o v0 v1) known cost u ∧ u.regs 0 = o := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 130) 1 = v1 &&& 0xff := h.know (130, 1, _) (by simp)
  x86_block text
  simp only [zeroAdd, run.stack, a0]
  refine ⟨h.get user (by decide), ?_⟩
  rw [flagged, lowByte, ite_eq_left (by simpa using none)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    h.seat⟩, r0⟩

set_option maxHeartbeats 1000000 in
-- The proof runs a long block of machine code.
/-- With a Taproot input and one spent output for each input the function
starts to look at the outputs. -/
theorem startExtra (user : Canonical p)
    (code : Linked p I start (body, btcdAMD64NewTxSigHashesBody))
    (h : Filling p H sp g depth I start o (Runs (body + 1089) sp g)
      (bodyFields link tx ptr len cap o v0 v1) known cost s) (new : v1 &&& 0xff ≠ 0)
    (cell : Span (fun x => p.readable x ∧ I x) (tx + 16) 8)
    (count : readLE start (tx + 16) 8 = len) :
    CheckedArrives p s fun u =>
      Filling p H sp g depth I start o (Runs (body + 1161) sp g)
        (bodyFields link tx ptr len cap o v0 v1) known cost u ∧ u.regs 1 = len ∧ u.regs 6 = tx ∧
        u.regs 3 = ptr ∧ u.regs 7 = word 0 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 130) 1 = v1 &&& 0xff := h.know (130, 1, _) (by simp)
  have a1 : readLE s.mem (sp + 288) 8 = tx := h.know (288, 8, _) (by simp)
  have a2 : readLE s.mem (sp + 304) 8 = len := h.know (304, 8, _) (by simp)
  have a3 : readLE s.mem (sp + 296) 8 = ptr := h.know (296, 8, _) (by simp)
  have a4 := (h.seat.locals.frame.read (cell.mono fun _ h => h.2)).trans count
  x86_block text
  simp only [zeroAdd, run.stack, a0]
  refine ⟨h.get user (by decide), ?_⟩
  rw [flagged, lowByte, ite_eq_right (by simpa using new)]
  x86_block text
  simp only [zeroAdd, run.stack, a1, a2, a4]
  refine ⟨h.get user (by decide), h.get user (by decide), user.read (cell.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_right (by simp)]
  x86_block text 1161
  simp only [zeroAdd, run.stack]
  exact ⟨h.get user (by decide), by dsimp only; decide, _, .refl,
    ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩, h.seat⟩, rfl, rfl, a3, rfl⟩

/-- The registers while the function looks at the output number `k`. -/
def Checking (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (o : Word) (l known : Fields) (cost : Nat) (tx ptr len : Word) (k : Nat)
    (s : State) : Prop :=
  Filling p H sp g depth I start o (Runs (body + 1161) sp g) l known cost s ∧ s.regs 1 = len ∧
    s.regs 6 = tx ∧ s.regs 3 = ptr ∧ s.regs 7 = word k

set_option maxHeartbeats 1000000 in
-- The proof runs a long block of machine code.
/-- An output is there. -/
theorem checkTurn (user : Canonical p)
    (code : Linked p I start (body, btcdAMD64NewTxSigHashesBody))
    (h : Checking p H sp g depth I start o (bodyFields link tx ptr len cap o v0 v1) known cost
      tx ptr len k s) (few : len.toNat < 2 ^ 63) (lt : k < len.toNat)
    (cell : Span (fun x => p.readable x ∧ I x) (ptr + word (8 * k)) 8)
    (some : readLE start (ptr + word (8 * k)) 8 ≠ 0) :
    CheckedArrives p s (Checking p H sp g depth I start o (bodyFields link tx ptr len cap o v0 v1)
      known cost tx ptr len (k + 1)) := by
  obtain ⟨h, r1, r6, r3, r7⟩ := h
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have shift : ptr + (word k <<< 3) = ptr + word (8 * k) := by rw [eightfold]
  have a0 := h.seat.locals.frame.read (cell.mono fun _ h => h.2)
  x86_block text
  rw [ite_eq_right (by
    rw [r1, r7, decide_eq_true_iff]
    exact not_le.mpr ((counter few lt.le).mpr lt))]
  x86_block text
  simp only [zeroAdd, addZero, r3, r7, shift, a0]
  refine ⟨user.read (cell.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_left (by simpa using some)]
  x86_block text 1161
  exact ⟨by dsimp only; decide, _, .refl, ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    h.seat⟩, r1, r6, r3, by
      change s.regs 7 + 1 = _
      rw [r7]
      exact (BitVec.ofNat_add _ _).symm⟩

set_option maxHeartbeats 1000000 in
-- The proof runs a long block of machine code.
/-- After the last output the function asks for the hash of the amounts. -/
theorem checkEnd (user : Canonical p)
    (code : Linked p I start (body, btcdAMD64NewTxSigHashesBody))
    (h : Checking p H sp g depth I start o (bodyFields link tx ptr len cap o v0 v1) known cost
      tx ptr len k s) (all : word k = len) (deep : 8 ≤ depth) :
    CheckedArrives p s fun u =>
      Filling p H sp g depth I start o (Calls btcdAMD64HashInputAmountsBase (body + 1193) sp g)
        (bodyFields link tx ptr len cap o v0 v1) known cost u ∧ u.regs 0 = tx ∧ u.regs 3 = ptr ∧
        u.regs 1 = len := by
  obtain ⟨h, r1, r6, r3, r7⟩ := h
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  rw [ite_eq_left (by rw [r1, r7, all, decide_eq_true_iff])]
  x86_block text
  simp only [zeroAdd, run.stack]
  exact ⟨h.get user (by decide), below user h.seat.locals.frame deep, by dsimp only; decide, _,
    .refl, .asked h.seat deep (enters% run) (by decide), r6, r3, r1⟩

set_option maxHeartbeats 1000000 in
-- The proof runs a long block of machine code.
/-- The hash of the amounts goes to its place, and the function asks for the hash of the scripts. -/
theorem moveAmounts (user : Canonical p)
    (code : Linked p I start (body, btcdAMD64NewTxSigHashesBody))
    (h : Filling p H sp g depth I start o (Runs (body + 1193) sp g)
      (quad 0 w ++ bodyFields link tx ptr len cap o v0 v1) known cost s)
    (free : Segwit.Avoid known [(192, 64)] 256) (deep : 8 ≤ depth) :
    CheckedArrives p s fun u =>
      Filling p H sp g depth I start o (Calls btcdAMD64HashInputScriptsBase (body + 1292) sp g)
        (bodyFields link tx ptr len cap o v0 v1) (quad 224 w ++ known) cost u ∧ u.regs 0 = tx ∧
        u.regs 3 = ptr ∧ u.regs 1 = len := by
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
  to_result 132 140 224 0 1
  move_result 148 156 240 2 3
  have a1 : readLE m0 (sp + 288) 8 = tx := seat.locals.holds (288, 8, _) (by simp)
  have a2 : readLE m0 (sp + 304) 8 = len := seat.locals.holds (304, 8, _) (by simp)
  have a3 : readLE m0 (sp + 296) 8 = ptr := seat.locals.holds (296, 8, _) (by simp)
  x86_block text
  simp only [zeroAdd, run.stack, a1, a2, a3]
  have frame := seat.locals.frame
  exact ⟨view user (o := 288) (n := 8) frame (by change _ ≤ 320; decide),
    view user (o := 296) (n := 8) frame (by change _ ≤ 320; decide),
    view user (o := 304) (n := 8) frame (by change _ ≤ 320; decide),
    view user (o := 312) (n := 8) frame (by change _ ≤ 320; decide),
    below user frame deep, by dsimp only; decide, _, .refl,
    .asked (seat.forget (by simp) (by simp +contextual)) deep (enters% run) (by decide), rfl, rfl,
    rfl⟩

set_option maxHeartbeats 1000000 in
-- The proof runs a long block of machine code.
/-- The hash of the scripts goes to its place. -/
theorem moveScripts (user : Canonical p)
    (code : Linked p I start (body, btcdAMD64NewTxSigHashesBody))
    (h : Filling p H sp g depth I start o (Runs (body + 1292) sp g)
      (quad 0 w ++ bodyFields link tx ptr len cap o v0 v1) (quad 224 w1 ++ known) cost s)
    (free : Segwit.Avoid known [(192, 64)] 256) :
    CheckedArrives p s fun u =>
      Filling p H sp g depth I start o (Runs (body + 1138) sp g)
        (bodyFields link tx ptr len cap o v0 v1) (quad 192 w ++ (quad 224 w1 ++ known)) cost u ∧
        u.regs 0 = o := by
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
  to_result 132 140 192 0 1
  move_result 148 156 208 2 3
  x86_block text
  exact ⟨by dsimp only; decide, _, .refl, ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    seat.forget (by simp) (by simp +contextual)⟩, rfl⟩

end BtcLean.Impl.ISA.X86.SigHashes
