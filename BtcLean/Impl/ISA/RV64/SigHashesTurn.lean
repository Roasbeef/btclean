import BtcLean.Impl.ISA.RV64.SigHashesCompare

/-!
  # One turn of the scan in newTxSigHashes on RV64

  This module follows the function from the result of the comparison to the
  next input. It tests the script of the spent output and sets one of the two
  flags.

  Checked claims:
  * A null outpoint sets the flag for the version 0 rules and ends the turn.
  * The test of the script finds the Taproot programs.
  * When both flags are set the function stops the scan.
-/

namespace BtcLean.Impl.ISA.RV64.SigHashes

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Taproot
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SigHashes (NullAt TapAt)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g link tx ptr len cap o v0 v1 table n row : Word}
  {depth cost k : Nat} {I : Word → Prop} {start : Memory} {s : State}

/-- The state after the scan with the two flags in registers. -/
structure Decided (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (o link tx ptr len cap n : Word) (cost : Nat) (v0 v1 : Word)
    (s : State) : Prop where
  /-- The frame and the result. -/
  hold : Filling p H sp g depth I start o (body + 430) (scanFields link tx ptr len cap o n) [] cost
    s
  /-- The transaction. -/
  tx : s.regs 5 = tx
  /-- An input needs the version 0 rules. -/
  old : s.regs 13 &&& 0xff = v0 &&& 0xff
  /-- An input needs the Taproot rules. -/
  new : s.regs 12 &&& 0xff = v1 &&& 0xff

/-- The state at the start of a turn. -/
def Turning (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (o link tx ptr len cap table n : Word) (cost k : Nat) (v0 v1 : Word)
    (s : State) : Prop :=
  Scanning p H sp g depth I start o link tx ptr len cap table n cost (body + 148) k v0 v1 s ∧
    s.regs 5 = tx

/-- The function goes to the next input. -/
theorem scanStep (code : Linked p I start (body, btcdRV64NewTxSigHashesBody)) {w1 : Word}
    (h : Scanning p H sp g depth I start o link tx ptr len cap table n cost (body + 140) k v0 v1 s)
    (new : s.regs 5 &&& 0xff = w1 &&& 0xff) :
    CheckedArrives p s
      (Turning p H sp g depth I start o link tx ptr len cap table n cost (k + 1) v0 w1) := by
  obtain ⟨h, regs⟩ := h
  refine from_pc h.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 288) 8 = tx := h.know (288, 8, _) (by simp)
  rv_until text ex 148
  simp only [h.stack, a0]
  exact ⟨h.get (by decide), _, .refl, ⟨h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl,
    ⟨(congrArg (· + 8) regs.table).trans (nextRow _ _), regs.count, regs.len, regs.ptr,
      regs.object, (congrArg (· + 1) regs.index).trans (BitVec.ofNat_add _ _).symm, regs.old,
      new⟩⟩, rfl⟩

/-- A null outpoint ends the turn. -/
theorem scanNull (code : Linked p I start (body, btcdRV64NewTxSigHashesBody))
    (h : Scanning p H sp g depth I start o link tx ptr len cap table n cost (body + 296) k v0 v1 s)
    (bit : s.regs 5 = 0 ∨ s.regs 5 = 1) :
    CheckedArrives p s fun u =>
      (s.regs 5 = 1 ∧ Turning p H sp g depth I start o link tx ptr len cap table n cost (k + 1) 1 v1
        u) ∨
      Scanning p H sp g depth I start o link tx ptr len cap table n cost (body + 312) k v0 v1
        u := by
  have regs := h.2
  refine from_pc h.1.pc ?_
  have text := code.now h.1.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  rcases bit with zero | one
  · rw [ite_eq_left (by rw [zero]; rfl)]
    exact ⟨_, .refl, .inr ⟨h.1.goto ⟨by dsimp only; decide, h.1.stack, h.1.thread⟩ rfl,
      regs.kept fun i lo hi => by
        have a : i ≠ 5 := by omega
        simp [put_apply, a]⟩⟩
  rw [ite_eq_right (by rw [one]; decide)]
  rv_window text ex
  refine CheckedArrives.next (scanStep code (v0 := 1) (w1 := v1) (k := k) (o := o) (link := link)
    (tx := tx) (ptr := ptr) (len := len) (cap := cap) (table := table) (n := n) (cost := cost)
    ⟨h.1.goto ⟨by dsimp only; decide, h.1.stack, h.1.thread⟩ rfl, regs.table, regs.count, regs.len,
      regs.ptr, regs.object, regs.index, rfl, regs.new⟩ regs.new) fun u done =>
      ⟨u, .refl, .inl ⟨one, done⟩⟩

/-- The function tests the script of the spent output. -/
theorem scanScript (code : Linked p I start (body, btcdRV64NewTxSigHashesBody))
    (h : Scanning p H sp g depth I start o link tx ptr len cap table n cost (body + 312) k v0 v1 s)
    (few : len.toNat < 2 ^ 63) (lt : k < len.toNat)
    (cell : Span (fun x => p.readable x ∧ I x) (ptr + word (8 * k)) 8)
    (lined : (ptr + word (8 * k)).toNat % 8 = 0)
    (at_ : readLE start (ptr + word (8 * k)) 8 = row) (some : row ≠ 0)
    (record : Span (fun x => p.readable x ∧ I x) row 32) (even : row.toNat % 8 = 0)
    (script : Span (fun x => p.readable x ∧ I x) (readLE start (row + 8) 8)
      (readLE start (row + 16) 8).toNat) :
    CheckedArrives p s fun u =>
      Scanning p H sp g depth I start o link tx ptr len cap table n cost (body + 380) k v0 v1 u ∧
        (u.regs 5 ≠ 0 ↔ TapAt start row) := by
  obtain ⟨h, regs⟩ := h
  refine from_pc h.pc ?_
  have frame := h.seat.locals.frame
  have text := code.now frame
  have ex := code.1
  dsimp only at text ex
  have shift : (word k <<< 3) + ptr = ptr + word (8 * k) := by
    rw [eightfold]
    exact BitVec.add_comm _ _
  have a0 := (frame.read (cell.mono fun _ h => h.2)).trans at_
  have a1 : readLE s.mem (row + 16) 8 = readLE start (row + 16) 8 :=
    frame.read ((record.field 16 8 (by decide)).mono fun _ h => h.2)
  have a2 : readLE s.mem (row + 8) 8 = readLE start (row + 8) 8 :=
    frame.read ((record.field 8 8 (by decide)).mono fun _ h => h.2)
  rv_window text ex
  rw [ite_eq_right (by
    rw [regs.index, regs.len, decide_eq_true_iff, Int.not_le, counter few lt.le]; exact lt)]
  rv_window text ex
  simp only [regs.index, regs.ptr, shift, a0]
  refine ⟨⟨lined, cell.mono fun _ h => h.1⟩, ?_⟩
  rw [ite_eq_right (by simpa using some)]
  have finish (r : Nat → Word) (same : ∀ i, 6 ≤ i → i ≤ 13 → r i = s.regs i)
      (stack : r 2 = s.regs 2) (thread : r 27 = s.regs 27) (no : ¬TapAt start row) :
      CheckedArrives p ⟨body + 378, r, s.mem⟩ fun u =>
        Scanning p H sp g depth I start o link tx ptr len cap table n cost (body + 380) k v0 v1 u ∧
          (u.regs 5 ≠ 0 ↔ TapAt start row) := by
    rv_until text ex 380
    refine ⟨_, .refl, ⟨h.goto ⟨by dsimp only; decide, stack.trans h.stack, thread.trans h.thread⟩
      rfl, regs.kept fun i lo hi => ?_⟩, fun ne => absurd rfl ne, fun yes => absurd yes no⟩
    have a : i ≠ 5 := by omega
    simp [put_apply, a, same i lo hi]
  have other (i : Nat) (lo : 6 ≤ i) (hi : i ≤ 13) : i ≠ 0 ∧ i ≠ 5 ∧ i ≠ 14 ∧ i ≠ 15 := by omega
  rv_window text ex
  simp only [a1]
  refine ⟨⟨lined_word (k := 16) even rfl, (record.field 16 8 (by decide)).mono fun _ h => h.1⟩, ?_⟩
  by_cases size : readLE start (row + 16) 8 = 34
  swap
  · rw [ite_eq_left (by
      simp only [bne_iff_ne, ne_eq]
      intro no
      exact size (by bv_omega))]
    exact finish _ (fun i lo hi => by simp [put_apply, other i lo hi]) rfl rfl
      fun yes => size yes.1
  rw [ite_eq_right (by rw [size]; decide)]
  rw [size] at script
  have high : (readLE start (row + 8) 8).toNat + 34 ≤ 2 ^ 64 := script.1
  have first := script.field 0 1 (by decide)
  have second := script.field 1 1 (by decide)
  rw [show readLE start (row + 8) 8 + word 0 = _ from BitVec.add_zero _] at first
  have b0 : readLE s.mem (readLE start (row + 8) 8) 1 = readLE start (readLE start (row + 8) 8) 1 :=
    frame.read (first.mono fun _ h => h.2)
  have b1 : readLE s.mem (readLE start (row + 8) 8 + 1) 1 =
      readLE start (readLE start (row + 8) 8 + 1) 1 := frame.read (second.mono fun _ h => h.2)
  rv_window text ex
  simp only [a2, b0]
  refine ⟨⟨lined_word (k := 8) even rfl, (record.field 8 8 (by decide)).mono fun _ h => h.1⟩,
    ⟨Nat.mod_one _, first.mono fun _ h => h.1⟩, ?_⟩
  by_cases op : readLE start (readLE start (row + 8) 8) 1 = 0x51
  swap
  · rw [ite_eq_left (by simpa using Ne.symm op)]
    exact finish _ (fun i lo hi => by simp [put_apply, other i lo hi]) rfl rfl
      fun yes => op yes.2.1
  rw [ite_eq_right (by rw [op]; decide)]
  rv_window text ex
  simp only [b1]
  refine ⟨⟨Nat.mod_one _, second.mono fun _ h => h.1⟩, ?_⟩
  by_cases push : readLE start (readLE start (row + 8) 8 + 1) 1 = 0x20
  swap
  · rw [ite_eq_left (by simpa using Ne.symm push)]
    exact finish _ (fun i lo hi => by simp [put_apply, other i lo hi]) rfl rfl
      fun yes => push yes.2.2
  rw [ite_eq_right (by rw [push]; decide)]
  rv_until text ex 380
  refine ⟨_, .refl, ⟨h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl,
    regs.kept fun i lo hi => by simp [put_apply, other i lo hi]⟩,
    fun _ => ⟨size, op, push⟩, fun _ => ?_⟩
  change readLE start (row + 8) 8 + 2 ≠ 0
  bv_omega

/-- The flag for the Taproot rules is set. -/
theorem setFlag (a v : Word) (same : a &&& 0xff = v &&& 0xff) :
    (1 ||| a) &&& 0xff = (v ||| 1) &&& 0xff := by bv_decide

/-- The function sets one of the two flags. -/
theorem scanJudge (code : Linked p I start (body, btcdRV64NewTxSigHashesBody))
    (h : Scanning p H sp g depth I start o link tx ptr len cap table n cost (body + 380) k v0 v1
      s) :
    CheckedArrives p s fun u => ∃ w0 w1 : Word,
      (s.regs 5 = 0 ∧ w0 = 1 ∧ w1 = v1 ∨ s.regs 5 ≠ 0 ∧ w0 = v0 ∧ w1 = v1 ||| 1) ∧
      (Turning p H sp g depth I start o link tx ptr len cap table n cost (k + 1) w0 w1 u ∨
        (w0 &&& 0xff ≠ 0 ∧ w1 &&& 0xff ≠ 0) ∧
          Decided p H sp g depth I start o link tx ptr len cap n cost w0 w1 u) := by
  obtain ⟨h, regs⟩ := h
  refine from_pc h.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have finish (r : Nat → Word) (w0 w1 : Word) (same : ∀ i, 6 ≤ i → i ≤ 12 → r i = s.regs i)
      (five : r 5 = s.regs 5) (stack : r 2 = s.regs 2) (thread : r 27 = s.regs 27)
      (what : s.regs 5 = 0 ∧ w0 = 1 ∧ w1 = v1 ∨ s.regs 5 ≠ 0 ∧ w0 = v0 ∧ w1 = v1 ||| 1)
      (old : r 13 &&& 0xff = w0 &&& 0xff) :
      CheckedArrives p ⟨body + 386, r, s.mem⟩ fun u => ∃ w0 w1 : Word,
      (s.regs 5 = 0 ∧ w0 = 1 ∧ w1 = v1 ∨ s.regs 5 ≠ 0 ∧ w0 = v0 ∧ w1 = v1 ||| 1) ∧
      (Turning p H sp g depth I start o link tx ptr len cap table n cost (k + 1) w0 w1 u ∨
        (w0 &&& 0xff ≠ 0 ∧ w1 &&& 0xff ≠ 0) ∧
          Decided p H sp g depth I start o link tx ptr len cap n cost w0 w1 u) := by
    have a2 : readLE s.mem (sp + 288) 8 = tx := h.know (288, 8, _) (by simp)
    have low : ((if (0 : Word).toNat < (r 5).toNat then 1 else 0) ||| r 12) &&& 0xff =
        w1 &&& 0xff := by
      rw [five, same 12 (by decide) (by decide)]
      rcases what with ⟨none, -, rfl⟩ | ⟨some, -, rfl⟩
      · rw [ite_eq_right (by rw [none]; decide)]
        exact (congrArg (· &&& 0xff) (BitVec.zero_or ..)).trans regs.new
      rw [ite_eq_left (show (0 : Word).toNat < _ from
        Nat.pos_of_ne_zero fun no => some (BitVec.eq_of_toNat_eq no))]
      exact setFlag _ _ regs.new
    rv_window text ex
    generalize ((if (0 : Word).toNat < (r 5).toNat then 1 else 0) ||| r 12) = e at low ⊢
    generalize (if (0 : Word).toNat < (r 5).toNat then (1 : Word) else 0) = e'
    have next (q : Nat → Word) (at5 : q 5 = e) (keep : ∀ i, i ≠ 5 → i ≠ 14 → q i = r i) :
        CheckedArrives p ⟨body + 140, q, s.mem⟩ fun u => ∃ w0 w1 : Word,
          (s.regs 5 = 0 ∧ w0 = 1 ∧ w1 = v1 ∨ s.regs 5 ≠ 0 ∧ w0 = v0 ∧ w1 = v1 ||| 1) ∧
          (Turning p H sp g depth I start o link tx ptr len cap table n cost (k + 1) w0 w1 u ∨
            (w0 &&& 0xff ≠ 0 ∧ w1 &&& 0xff ≠ 0) ∧
              Decided p H sp g depth I start o link tx ptr len cap n cost w0 w1 u) := by
      have all (i : Nat) (lo : 6 ≤ i) (hi : i ≤ 12) : q i = s.regs i :=
        (keep i (by omega) (by omega)).trans (same i lo hi)
      refine CheckedArrives.next (scanStep code (v0 := w0) (v1 := v1) (w1 := w1) ⟨h.goto ⟨rfl,
        (keep 2 (by decide) (by decide)).trans (stack.trans h.stack),
        (keep 27 (by decide) (by decide)).trans (thread.trans h.thread)⟩ rfl, ?_⟩
          ((congrArg (· &&& 0xff) at5).trans low)) fun u done => ⟨u, .refl, w0, w1, what, .inl done⟩
      exact ⟨(all 6 (by decide) (by decide)).trans regs.table,
        (all 7 (by decide) (by decide)).trans regs.count,
        (all 8 (by decide) (by decide)).trans regs.len,
        (all 9 (by decide) (by decide)).trans regs.ptr,
        (all 10 (by decide) (by decide)).trans regs.object,
        (all 11 (by decide) (by decide)).trans regs.index,
        (congrArg (· &&& 0xff) (keep 13 (by decide) (by decide))).trans old,
        (congrArg (· &&& 0xff) (all 12 (by decide) (by decide))).trans regs.new⟩
    rw [old]
    by_cases none : w0 &&& 0xff = 0
    · rw [ite_eq_left (by simpa using none)]
      exact next _ rfl fun i no no' => by simp [put_apply, no, no']
    rw [ite_eq_right (by simpa using none)]
    rv_window text ex
    rw [low]
    by_cases none' : w1 &&& 0xff = 0
    · rw [ite_eq_left (by simpa using none')]
      exact next _ rfl fun i no no' => by simp [put_apply, no, no']
    rw [ite_eq_right (by simpa using none')]
    rv_until text ex 430
    simp only [stack, h.stack, a2]
    exact ⟨h.get (by decide), _, .refl, w0, w1, what, .inr ⟨⟨none, none'⟩, h.goto
      ⟨by dsimp only; decide, stack.trans h.stack, thread.trans h.thread⟩ rfl, rfl, old, low⟩⟩
  rv_window text ex
  by_cases zero : s.regs 5 = 0
  · rw [ite_eq_right (by simpa using zero)]
    rv_until text ex 386
    refine finish _ 1 v1 (fun i lo hi => ?_) rfl rfl rfl (.inl ⟨zero, rfl, rfl⟩) rfl
    have a : i ≠ 13 := by omega
    simp [put_apply, a]
  rw [ite_eq_left (by simpa using zero)]
  exact finish _ v0 (v1 ||| 1) (fun _ _ _ => rfl) rfl rfl rfl (.inr ⟨zero, rfl, rfl⟩) regs.old

end BtcLean.Impl.ISA.RV64.SigHashes
