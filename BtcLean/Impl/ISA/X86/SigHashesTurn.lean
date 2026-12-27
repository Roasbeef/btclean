import BtcLean.Impl.ISA.X86.SigHashesCompare
import BtcLean.Impl.ISA.X86.SigHashesScan

/-!
  # The verdict on one input in newTxSigHashes on x86-64

  After the test of the outpoint, newTxSigHashes reads the script of the spent
  output. A Taproot program sets one flag and another script sets the other
  flag. When both flags are set the scan ends early.

  Checked claims:
  * A null outpoint sets the flag for the version 0 rules.
  * A Taproot program sets the flag for the Taproot rules.
  * Another script sets the flag for the version 0 rules.
-/

namespace BtcLean.Impl.ISA.X86.SigHashes

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SigHashes (NullAt TapAt)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Taproot

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g link tx ptr len cap o v0 v1 table n row : Word}
  {depth cost k : Nat} {I : Word → Prop} {start : Memory} {s : State}

/-- The state after the scan with the two flags in registers. -/
structure Decided (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (o link tx ptr len cap table n : Word) (cost : Nat) (v0 v1 : Word)
    (s : State) : Prop where
  /-- The frame and the result. -/
  hold : Filling p H sp g depth I start o (Runs (body + 482) sp g)
    (scanFields link tx ptr len cap o table n) [] cost s
  /-- The transaction. -/
  tx : s.regs 1 = tx
  /-- An input needs the version 0 rules. -/
  old : s.regs 11 &&& 0xff = v0 &&& 0xff
  /-- An input needs the Taproot rules. -/
  new : s.regs 12 &&& 0xff = v1 &&& 0xff

/-- The test of the result of the comparison. -/
theorem equalTest (x : Word) : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
    (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 x))))) == (0 : Word)) =
      decide (x.truncate 8 = (0 : BitVec 8)) := by
  by_cases zero : x.truncate 8 = (0 : BitVec 8)
  · rw [decide_eq_true zero]
    bv_decide
  rw [decide_eq_false zero]
  bv_decide

set_option maxHeartbeats 1000000 in
-- The proof runs a long block of machine code.
/-- After the comparison the function reads its registers again. A null
outpoint ends the turn. -/
theorem scanNull (user : Canonical p)
    (code : Linked p I start (body, btcdAMD64NewTxSigHashesBody))
    (h : Filling p H sp g depth I start o (Runs (body + 270) sp g)
      ([(200, 8, word k), (130, 1, v1 &&& 0xff), (131, 1, v0 &&& 0xff)] ++
        scanFields link tx ptr len cap o table n) [] cost s) :
    CheckedArrives p s fun u =>
      ((s.regs 0).truncate 8 ≠ (0 : BitVec 8) ∧ Scanning p H sp g depth I start o link tx ptr len
        cap table n cost (body + 160) (k + 1) 1 v1 u) ∨
      Scanning p H sp g depth I start o link tx ptr len cap table n cost (body + 371) k v0 v1
        u := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 288) 8 = tx := h.know (288, 8, _) (by simp)
  have a1 : readLE s.mem (sp + 256) 8 = table := h.know (256, 8, _) (by simp)
  have a2 : readLE s.mem (sp + 208) 8 = n := h.know (208, 8, _) (by simp)
  have a3 : readLE s.mem (sp + 304) 8 = len := h.know (304, 8, _) (by simp)
  have a4 : readLE s.mem (sp + 296) 8 = ptr := h.know (296, 8, _) (by simp)
  have a5 : readLE s.mem (sp + 200) 8 = word k := h.know (200, 8, _) (.head _)
  have a6 : readLE s.mem (sp + 130) 1 = v1 &&& 0xff := h.know (130, 1, _) (by simp)
  have a7 : readLE s.mem (sp + 131) 1 = v0 &&& 0xff := h.know (131, 1, _) (by simp)
  x86_block text
  simp only [zeroAdd, run.stack, a0, a1, a2, a3, a4, a5, a6, a7]
  refine ⟨h.get user (by decide), h.get user (by decide), h.get user (by decide),
    h.get user (by decide), h.get user (by decide), h.get user (by decide),
    h.get user (by decide), h.get user (by decide), h.get user (by decide), ?_⟩
  rw [equalTest]
  by_cases other : (s.regs 0).truncate 8 = (0 : BitVec 8)
  · rw [ite_eq_left (by simpa using other)]
    refine ⟨by dsimp only; decide, _, .refl, .inr ⟨⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩,
      h.seat.forget (by simp +contextual) (by simp)⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      lowByte _,
        lowByte _⟩⟩
  rw [ite_eq_right (by simpa using other)]
  x86_block text
  x86_block text 160
  refine ⟨by dsimp only; decide, _, .refl, .inl ⟨other, ⟨⟨rfl, run.stack, run.thread, run.low,
    run.high⟩, h.seat.forget (by simp +contextual) (by simp)⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl,
      (BitVec.ofNat_add _ _).symm⟩, rfl, ?_⟩⟩
  change BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
    (v1 &&& 0xff)))) &&& 0xff = v1 &&& 0xff
  bv_decide

/-- The comparison of a byte in memory. -/
theorem byteTest (m : Memory) (a : Word) (c : BitVec 8) :
    (readLE m a 1 <<< 56 == BitVec.zeroExtend 64 c <<< 56) =
      decide (readLE m a 1 = BitVec.zeroExtend 64 c) := by
  rw [Btcd.RiscV.readByte]
  generalize m a = b
  by_cases same : b = c
  · subst same
    simp
  rw [decide_eq_false (by bv_decide)]
  bv_decide

set_option maxHeartbeats 1000000 in
-- The proof runs a long block of machine code.
/-- The function tests the script of the spent output. -/
theorem scanScript (user : Canonical p)
    (code : Linked p I start (body, btcdAMD64NewTxSigHashesBody))
    (h : Scanning p H sp g depth I start o link tx ptr len cap table n cost (body + 371) k v0 v1 s)
    (few : len.toNat < 2 ^ 63) (lt : k < len.toNat)
    (cell : Span (fun x => p.readable x ∧ I x) (ptr + word (8 * k)) 8)
    (at_ : readLE start (ptr + word (8 * k)) 8 = row) (some : row ≠ 0)
    (record : Span (fun x => p.readable x ∧ I x) row 32)
    (script : Span (fun x => p.readable x ∧ I x) (readLE start (row + 8) 8)
      (readLE start (row + 16) 8).toNat) :
    CheckedArrives p s fun u =>
      Scanning p H sp g depth I start o link tx ptr len cap table n cost (body + 427) k v0 v1 u ∧
        (u.regs 12 ≠ 0 ↔ TapAt start row) := by
  have run := h.hold.run
  refine from_pc run.pc ?_
  have frame := h.hold.seat.locals.frame
  have text := code.now frame
  have ex := code.1
  dsimp only at text ex
  have shift : ptr + (word k <<< 3) = ptr + word (8 * k) := by rw [eightfold]
  have a0 := (frame.read (cell.mono fun _ h => h.2)).trans at_
  have a1 : readLE s.mem (row + 16) 8 = readLE start (row + 16) 8 :=
    frame.read ((record.field 16 8 (by decide)).mono fun _ h => h.2)
  have a2 : readLE s.mem (row + 8) 8 = readLE start (row + 8) 8 :=
    frame.read ((record.field 8 8 (by decide)).mono fun _ h => h.2)
  x86_block text
  rw [ite_eq_right (by
    rw [h.regs.index, h.regs.len, decide_eq_true_iff]
    exact not_le.mpr ((counter few lt.le).mpr lt))]
  x86_block text
  simp only [zeroAdd, addZero, h.regs.index, h.regs.ptr, shift, a0]
  refine ⟨user.read (cell.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_right (by simpa using some)]
  x86_block text
  simp only [zeroAdd, a1]
  refine ⟨user.read ((record.field 16 8 (by decide)).mono fun _ h => h.1), ?_⟩
  have finish (r : Nat → Word) (f : Flags) (same : ∀ i, i ≠ 11 → i ≠ 12 → r i = s.regs i)
      (flag : r 11 = s.regs 11) (what : r 12 ≠ 0 ↔ TapAt start row) :
      CheckedArrives p ⟨body + 427, r, f, s.mem, s.fsBase⟩ fun u =>
        Scanning p H sp g depth I start o link tx ptr len cap table n cost (body + 427) k v0 v1 u ∧
          (u.regs 12 ≠ 0 ↔ TapAt start row) := by
    have same' (i : Nat) (small : i ≠ 11 ∧ i ≠ 12) : r i = s.regs i := same i small.1 small.2
    refine ⟨by dsimp only; decide, _, .refl, ⟨⟨⟨rfl, ?_, ?_, ?_, ?_⟩, h.hold.seat⟩,
      h.regs.kept same, (congrArg (· &&& 0xff) flag).trans h.old,
        (congrArg (· &&& 0xff) (same' 10 (by decide))).trans h.new⟩, what⟩
    exacts [(same' _ (by decide)).trans run.stack, (same' _ (by decide)).trans run.thread,
      (same' _ (by decide)).trans run.low, (same' _ (by decide)).trans run.high]
  by_cases size : readLE start (row + 16) 8 = 34
  swap
  · rw [ite_eq_left (by simpa using size)]
    x86_block text 427
    exact finish _ _ (fun i _ no => by simp [X86.put, no]) rfl
      ⟨fun ne => absurd rfl ne, fun yes => absurd yes.1 size⟩
  rw [ite_eq_right (by simpa using size)]
  rw [size] at script
  have high : (readLE start (row + 8) 8).toNat + 34 ≤ 2 ^ 64 := script.1
  have first := script.field 0 1 (by decide)
  have second := script.field 1 1 (by decide)
  rw [show readLE start (row + 8) 8 + BitVec.ofNat 64 0 = _ from BitVec.add_zero _] at first
  have b0 : readLE s.mem (readLE start (row + 8) 8) 1 = readLE start (readLE start (row + 8) 8) 1 :=
    frame.read (first.mono fun _ h => h.2)
  have b1 : readLE s.mem (readLE start (row + 8) 8 + 1) 1 =
      readLE start (readLE start (row + 8) 8 + 1) 1 := frame.read (second.mono fun _ h => h.2)
  x86_block text
  simp only [zeroAdd, addZero, a2, b0]
  refine ⟨user.read ((record.field 8 8 (by decide)).mono fun _ h => h.1),
    user.read (first.mono fun _ h => h.1), ?_⟩
  rw [byteTest]
  by_cases op : readLE start (readLE start (row + 8) 8) 1 = 0x51
  swap
  · rw [ite_eq_left (by simpa using op)]
    x86_block text 427
    exact finish _ _ (fun i _ no => by simp [X86.put, no]) rfl
      ⟨fun ne => absurd rfl ne, fun yes => absurd yes.2.1 op⟩
  rw [ite_eq_right (by simpa using op)]
  x86_block text
  simp only [zeroAdd, b1]
  refine ⟨user.read (second.mono fun _ h => h.1), ?_⟩
  rw [byteTest]
  by_cases push : readLE start (readLE start (row + 8) 8 + 1) 1 = 0x20
  swap
  · rw [ite_eq_left (by simpa using push)]
    x86_block text 427
    exact finish _ _ (fun i _ no => by simp [X86.put, no]) rfl
      ⟨fun ne => absurd rfl ne, fun yes => absurd yes.2.2 push⟩
  rw [ite_eq_right (by simpa using push)]
  x86_block text 427
  refine finish _ _ (fun i _ no => by simp [X86.put, no]) rfl
    ⟨fun _ => ⟨size, op, push⟩, fun _ => ?_⟩
  change readLE start (row + 8) 8 + 2 ≠ 0
  bv_omega

/-- The low byte of the new flag. -/
theorem joined (a b e : Word) : BitVec.zeroExtend 64 (BitVec.truncate 32
    ((a &&& ~~~255 ||| e) ||| b)) &&& 0xff = (e ||| b) &&& 0xff := by bv_decide

/-- The flag for the Taproot rules is set. -/
theorem setFlag (a v : Word) (same : a &&& 0xff = v &&& 0xff) :
    (1 ||| a) &&& 0xff = (v ||| 1) &&& 0xff := by bv_decide

set_option maxHeartbeats 1000000 in
-- The proof runs a long block of machine code.
/-- The function sets one of the two flags. -/
theorem scanJudge (code : Linked p I start (body, btcdAMD64NewTxSigHashesBody))
    (h : Scanning p H sp g depth I start o link tx ptr len cap table n cost (body + 427) k v0 v1
      s) :
    CheckedArrives p s fun u => ∃ w0 w1 : Word,
      (s.regs 12 = 0 ∧ w0 = 1 ∧ w1 = v1 ∨ s.regs 12 ≠ 0 ∧ w0 = v0 ∧ w1 = v1 ||| 1) ∧
      (Scanning p H sp g depth I start o link tx ptr len cap table n cost (body + 160) (k + 1) w0 w1
        u ∨ (w0 &&& 0xff ≠ 0 ∧ w1 &&& 0xff ≠ 0) ∧ Decided p H sp g depth I start o link tx ptr len
          cap table n cost w0 w1 u) := by
  have run := h.hold.run
  refine from_pc run.pc ?_
  have text := code.now h.hold.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  have finish (r : Nat → Word) (f : Flags) (w0 w1 : Word)
      (same : ∀ i, i ≠ 11 → i ≠ 12 → r i = s.regs i)
      (what : s.regs 12 = 0 ∧ w0 = 1 ∧ w1 = v1 ∨ s.regs 12 ≠ 0 ∧ w0 = v0 ∧ w1 = v1 ||| 1)
      (old : r 11 &&& 0xff = w0 &&& 0xff) (new : r 12 &&& 0xff = w1 &&& 0xff) :
      CheckedArrives p ⟨body + 448, r, f, s.mem, s.fsBase⟩ fun u => ∃ w0 w1 : Word,
      (s.regs 12 = 0 ∧ w0 = 1 ∧ w1 = v1 ∨ s.regs 12 ≠ 0 ∧ w0 = v0 ∧ w1 = v1 ||| 1) ∧
      (Scanning p H sp g depth I start o link tx ptr len cap table n cost (body + 160) (k + 1) w0 w1
        u ∨ (w0 &&& 0xff ≠ 0 ∧ w1 &&& 0xff ≠ 0) ∧ Decided p H sp g depth I start o link tx ptr len
          cap table n cost w0 w1 u) := by
    have same' (i : Nat) (small : i ≠ 11 ∧ i ≠ 12) : r i = s.regs i := same i small.1 small.2
    have regs := h.regs.kept same
    have stack := (same' 4 (by decide)).trans run.stack
    have thread := (same' 14 (by decide)).trans run.thread
    have low := (same' 46 (by decide)).trans run.low
    have high := (same' 47 (by decide)).trans run.high
    x86_block text
    rw [flagged, old]
    have next (f : Flags) : CheckedArrives p ⟨body + 154, r, f, s.mem, s.fsBase⟩
        (Scanning p H sp g depth I start o link tx ptr len cap table n cost (body + 160) (k + 1)
          w0 w1) := by
      x86_block text 160
      refine ⟨by dsimp only; decide, _, .refl, ⟨⟨rfl, stack, thread, low, high⟩, h.hold.seat⟩,
        ⟨regs.tx, regs.table, regs.count, regs.len, regs.ptr, regs.zero,
          (congrArg (· + 1) regs.index).trans (BitVec.ofNat_add _ _).symm⟩, old, ?_⟩
      refine Eq.trans ?_ new
      change BitVec.zeroExtend 64 (BitVec.truncate 32 (r 12)) &&& 0xff = r 12 &&& 0xff
      bv_decide
    by_cases none : w0 &&& 0xff = 0
    · rw [ite_eq_left (by simpa using none)]
      exact arrives_mono (next _) fun u done => ⟨w0, w1, what, .inl done⟩
    rw [ite_eq_right (by simpa using none)]
    x86_block text
    rw [flagged, new]
    by_cases none' : w1 &&& 0xff = 0
    · rw [ite_eq_left (by simpa using none')]
      exact arrives_mono (next _) fun u done => ⟨w0, w1, what, .inl done⟩
    rw [ite_eq_right (by simpa using none')]
    x86_block text 482
    exact ⟨by dsimp only; decide, _, .refl, w0, w1, what, .inr ⟨⟨none, none'⟩,
      ⟨⟨rfl, stack, thread, low, high⟩, h.hold.seat⟩, regs.tx, old, new⟩⟩
  by_cases zero : s.regs 12 = 0
  · rw [ite_eq_right (by simpa using zero)]
    x86_block text 448
    refine finish _ _ 1 v1 (fun i no no' => by simp [X86.put, no, no'])
      (.inl ⟨zero, rfl, rfl⟩) rfl ?_
    refine Eq.trans ?_ h.new
    refine (joined _ _ _).trans ?_
    rw [ite_eq_right (by simpa using zero)]
    exact congrArg (· &&& 0xff) (BitVec.zero_or ..)
  rw [ite_eq_left (by simpa using zero)]
  x86_block text 448
  refine finish _ _ v0 (v1 ||| 1) (fun i _ no => by simp [X86.put, no])
    (.inr ⟨zero, rfl, rfl⟩) h.old ?_
  refine (joined _ _ _).trans ?_
  rw [ite_eq_left (by simpa using zero)]
  exact setFlag _ _ h.new

end BtcLean.Impl.ISA.X86.SigHashes
