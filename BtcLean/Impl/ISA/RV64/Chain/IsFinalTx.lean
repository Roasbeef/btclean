import BtcLean.Consensus.TxContextual
import BtcLean.Impl.ISA.BlockImages.CoreBlockRV64
import BtcLean.Impl.ISA.RV64.Chain.Objects

/-!
  # The test for the lock time of Core on RV64

  `IsFinalTx` compares the lock time with the height or with the time. If it has not passed,
  the function looks for an input with a sequence number that is not final.

  Checked claims:
  * `leads_isFinalTx`: the function decides `Final`.
  * `final_iff`: `Final` is the rule for the lock time.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (lockTimeThreshold sequenceFinal)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {cell a : Word} {m heap : Memory} {r u : Nat → Word}
  {body : TxBody} {height time : Nat}

/-- The lock time is disabled or has passed. -/
def Passed (lock : UInt32) (height time : Nat) : Prop :=
  lock = 0 ∨ lock.toNat < if lock.toNat < lockTimeThreshold then height else time

/-- The transaction may be in a block with this height and this time. -/
def Final (body : TxBody) (height time : Nat) : Prop :=
  Passed body.lockTime height time ∨ ∀ x ∈ body.inputs.val, x.sequence = sequenceFinal

/-- This is the rule for the lock time. -/
theorem final_iff {clock : LockTimeClock} {ctx : TxContext} :
    Final body ctx.height (ctx.timeFor clock) ↔ body.isLockTimeSatisfied clock ctx = true := by
  rw [TxBody.isLockTimeSatisfied_iff, TxBody.lockTimeSatisfied_iff_core, Final, Passed, or_assoc]

/-- The result of the function. -/
abbrev Told (P : Prop) (q : Nat → Word) : Prop := P ∧ q 10 = 1#64 ∨ ¬P ∧ q 10 = 0#64

/-- The function has returned the answer to `P`. -/
private abbrev Answered (r : Nat → Word) (m : Memory) (P : Prop) : State → Prop :=
  Returned ⟨coreRV64IsFinalTxBase, r, m⟩ [(r 2 - 32#64, 32)] fun q _ => Told P q

/-- The frame of the function. -/
private structure Frame (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  host : Host p lib cell heap
  code : Linked p CoreBlockRV64.image heap
  u2 : u 2 = r 2 - 32#64
  u16 : u 16 = cell
  kept : Keeps [3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] u r
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  sg : readLE heap (r 2 - 24#64) 8 = readLE heap cell 8
  changes : Changes [(r 2 - 32#64, 32)] m heap

set_option maxRecDepth 65536 in
private theorem finish {P : Prop} (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 8 (r 2 - 32#64, 32)) (frame : Frame p lib cell r m u heap)
    (told : Told P u) : Leads p lib ⟨coreRV64IsFinalTxBase + 84#64, u, heap⟩ (Answered r m P) := by
  obtain ⟨host, code, u2, u16, kept, s1, sg, changes⟩ := frame
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host
  have code' := code .isFinalTx
  rv_run code'
  rv_run code'
  rv_return
  exact told

/-- The word of a number of 32 bits after the extension of its sign. -/
private theorem extended (x : BitVec 32) : (x.signExtend 64).toNat =
    if x.toNat < 2 ^ 31 then x.toNat else x.toNat + (2 ^ 64 - 2 ^ 32) := by
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth_of_le (by decide), BitVec.msb_eq_decide]
  simp only [Nat.reducePow, Nat.reduceSub, decide_eq_true_eq]
  split <;> split <;> omega

/-- The program compares a sequence number with the last one. -/
private theorem last_sequence (x : UInt32) :
    x.toBitVec.signExtend 64 = 18446744073709551615#64 ↔ x = sequenceFinal := by
  have fits := x.toBitVec.isLt
  rw [← BitVec.toNat_inj, extended, ← UInt32.toBitVec_inj, ← BitVec.toNat_inj,
    show sequenceFinal.toBitVec.toNat = 4294967295 from rfl,
    show (18446744073709551615#64).toNat = 18446744073709551615 from rfl]
  split <;> omega

set_option maxRecDepth 65536 in
/-- The loop over the inputs. -/
private theorem loop {P : Prop} {x : TxIn} {xs : List TxIn} (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 8 (r 2 - 32#64, 32))
    (frame : Frame p lib cell r m u heap) (rows : Rows p (InputAt p) 104 a (x :: xs) heap)
    (room : a.toNat + 104 * (x :: xs).length < 2 ^ 63) (u15 : u 15 = a)
    (u13 : u 13 = a + BitVec.ofNat 64 (104 * (x :: xs).length))
    (u12 : u 12 = 18446744073709551615#64)
    (rule : P ↔ ∀ y ∈ x :: xs, y.sequence = sequenceFinal) :
    Leads p lib ⟨coreRV64IsFinalTxBase + 76#64, u, heap⟩ (Answered r m P) := by
  have step {x : TxIn} {n : Nat} {a : Word} {u : Nat → Word} (row : InputAt p a x heap)
      (frame : Frame p lib cell r m u heap) (u15 : u 15 = a)
      (u13 : u 13 = a + BitVec.ofNat 64 (104 * (n + 1))) (u12 : u 12 = 18446744073709551615#64)
      (bad : x.sequence ≠ sequenceFinal → ¬P)
      (good : x.sequence = sequenceFinal → ∀ u', Frame p lib cell r m u' heap →
        u' 15 = a + 104#64 → u' 13 = a + BitVec.ofNat 64 (104 * (n + 1)) →
        u' 12 = 18446744073709551615#64 →
        Leads p lib ⟨if a + BitVec.ofNat 64 (104 * (n + 1)) = a + 104#64 then
          coreRV64IsFinalTxBase + 102#64 else coreRV64IsFinalTxBase + 76#64, u', heap⟩
            (Answered r m P)) :
      Leads p lib ⟨coreRV64IsFinalTxBase + 76#64, u, heap⟩ (Answered r m P) := by
    have ⟨shown, fixed⟩ := row.record
    have frame' := frame
    obtain ⟨host, code, u2, u16, kept, s1, sg, -⟩ := frame'
    have number := row.sequence
    have code' := code .isFinalTx
    rv_run code' 84
    simp only [last_sequence]
    refine leads_branch (fun final => ?_) fun other => ?_
    · rv_run code' 102 76
      refine good final _ ?_ ?_ ?_ ?_
      · refine ⟨frame.host, frame.code, ?_, ?_, ?_, s1, sg, frame.changes⟩ <;> rv_fact
      all_goals rv_fact
    · rv_run code' 84
      refine finish (cell := cell) link stack ?_ (.inr ⟨bad other, ?_⟩)
      · refine ⟨frame.host, frame.code, ?_, ?_, ?_, s1, sg, frame.changes⟩ <;> rv_fact
      · rv_fact
  induction xs generalizing a x u with
  | nil =>
    refine step (n := 0) rows.1 frame u15 u13 u12 (fun other yes => other (rule.mp yes x (.head _)))
      fun final u frame u15 u13 u12 => ?_
    rw [ite_eq_left rfl]
    obtain ⟨host, code, u2, u16, kept, s1, sg, changes⟩ := frame
    have code' := code .isFinalTx
    rv_run code' 84
    refine finish (cell := cell) link stack ?_ (.inl ⟨rule.mpr (by simpa using final), ?_⟩)
    · constructor <;> rv_fact
    · rv_fact
  | cons y xs ih =>
    refine step (n := xs.length + 1) rows.1 frame u15 u13 u12
      (fun other yes => other (rule.mp yes x (.head _))) fun final u frame u15 u13 u12 => ?_
    rw [ite_eq_right (more_rows (by decide) room)]
    refine ih frame rows.2 (next_room room) u15 (u13.trans ?_) u12
      (rule.trans (by simp [final]))
    rw [BitVec.add_assoc]
    exact next_rows

set_option maxRecDepth 65536 in
/-- The test of the inputs. -/
private theorem inputs {P : Prop} {b : Word} {xs : List TxIn} (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 8 (r 2 - 32#64, 32))
    (frame : Frame p lib cell r m u heap) (object : Given p 8 (b, 128))
    (first : readLE m b 8 = a)
    (last : readLE m (b + 8#64) 8 = a + BitVec.ofNat 64 (104 * xs.length))
    (room : a.toNat + 104 * xs.length < 2 ^ 63) (rows : Rows p (InputAt p) 104 a xs heap)
    (rule : P ↔ ∀ y ∈ xs, y.sequence = sequenceFinal) (u14 : u 14 = b) (u10 : u 10 = 1#64) :
    Leads p lib ⟨coreRV64IsFinalTxBase + 56#64, u, heap⟩ (Answered r m P) := by
  have ⟨shown, fixed⟩ := object
  have frame' := frame
  obtain ⟨host, code, u2, u16, kept, s1, sg, changes⟩ := frame'
  have code' := code .isFinalTx
  cases xs with
  | nil =>
    rv_run code' 84
    refine leads_branch (fun _ => ?_) fun no => absurd (BitVec.add_zero a) no
    refine finish (cell := cell) link stack ?_ (.inl ⟨rule.mpr nofun, ?_⟩)
    · constructor <;> rv_fact
    · rv_fact
  | cons x xs =>
    rv_run code' 84 76
    refine leads_branch (fun yes => absurd yes (some_rows (by decide) room)) fun _ => ?_
    rv_run code' 76
    refine loop (cell := cell) link stack ?_ rows room ?_ ?_ ?_ rule
    · constructor <;> rv_fact
    all_goals rv_fact

/-- The program compares the lock time with the limit for heights. -/
private theorem is_height (x : BitVec 32) :
    499999999 < (x.signExtend 64).toNat ↔ ¬x.toNat < lockTimeThreshold := by
  have fits := x.isLt
  rw [extended, lockTimeThreshold]
  split <;> omega

/-- The program clears the upper half of the lock time. -/
private theorem low_half_word (x : BitVec 32) :
    x.signExtend 64 <<< 32 >>> 32 = BitVec.ofNat 64 x.toNat := by
  have fits := x.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, extended, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  split <;> omega

/-- The lock time zero. -/
private theorem is_zero (x : UInt32) : x.toBitVec.signExtend 64 = 0#64 ↔ x = 0 := by
  have fits := x.toBitVec.isLt
  rw [← BitVec.toNat_inj, extended, ← UInt32.toBitVec_inj, ← BitVec.toNat_inj,
    show (0 : UInt32).toBitVec.toNat = 0 from rfl, show (0#64).toNat = 0 from rfl]
  split <;> omega

set_option maxRecDepth 65536 in
/-- `IsFinalTx` decides whether the transaction at A0 may be in a block with the height A1 and the
time A2. -/
theorem leads_isFinalTx {tx : Tx} (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 8 (r 2 - 32#64, 32))
    (object : TxAt p (r 10) tx m) (r11 : r 11 = BitVec.ofNat 64 height) (low : height < 2 ^ 31)
    (r12 : r 12 = BitVec.ofNat 64 time) (early : time < 2 ^ 32) :
    Leads p lib ⟨coreRV64IsFinalTxBase, r, m⟩
      (Returned ⟨coreRV64IsFinalTxBase, r, m⟩ [(r 2 - 32#64, 32)] fun q _ =>
        Told (Final tx.body height time) q) := by
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host'
  have code' := code .isFinalTx
  obtain ⟨⟨shown, fixed⟩, ⟨_, start, first, last, room, rows⟩, _, _, _, lock, _, _, _⟩ := object
  have fits := tx.body.lockTime.toBitVec.isLt
  rv_run code' 84
  simp only [is_zero]
  refine leads_branch (fun none => ?_) fun some => ?_
  · refine finish (cell := cell) link stack ?_ (.inl ⟨.inl (.inl none), ?_⟩)
    · constructor <;> rv_fact
    · rv_fact
  rv_run code' 84
  simp only [is_height]
  have least := toInt_small (a := height) (by omega)
  have least' := toInt_small (a := time) (by omega)
  have value := toInt_small (a := tx.body.lockTime.toBitVec.toNat) (by omega)
  have rule : Final tx.body height time ↔ (tx.body.lockTime.toBitVec.toNat <
      if tx.body.lockTime.toBitVec.toNat < lockTimeThreshold then height else time) ∨
        ∀ x ∈ tx.body.inputs.val, x.sequence = sequenceFinal := by
    rw [Final, Passed, or_iff_right some]
    rfl
  refine leads_branch (fun late => ?_) fun soon => ?_
  · rw [ite_eq_right late] at rule
    rv_run code' 84
    simp only [low_half_word, least', value, Int.ofNat_lt]
    refine leads_branch (fun yes => ?_) fun no => ?_
    · refine finish (cell := cell) link stack ?_ (.inl ⟨rule.mpr (.inl yes), ?_⟩)
      · constructor <;> rv_fact
      · rv_fact
    refine inputs (cell := cell) link stack ?_ ⟨shown, fixed⟩ first last room rows
      (rule.trans (or_iff_right no)) ?_ ?_
    · constructor <;> rv_fact
    all_goals rv_fact
  · rw [ite_eq_left (not_not.mp soon)] at rule
    rv_run code' 84
    simp only [low_half_word, least, value, Int.ofNat_lt]
    refine leads_branch (fun yes => ?_) fun no => ?_
    · refine finish (cell := cell) link stack ?_ (.inl ⟨rule.mpr (.inl yes), ?_⟩)
      · constructor <;> rv_fact
      · rv_fact
    refine inputs (cell := cell) link stack ?_ ⟨shown, fixed⟩ first last room rows
      (rule.trans (or_iff_right no)) ?_ ?_
    · constructor <;> rv_fact
    all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
