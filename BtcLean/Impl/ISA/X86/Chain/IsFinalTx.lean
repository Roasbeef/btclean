import BtcLean.Impl.ISA.BlockImages.CoreBlockAMD64
import BtcLean.Impl.ISA.RV64.Chain.IsFinalTx
import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # The test for the lock time of Core on x86-64

  `IsFinalTx` compares the lock time with the height or with the time. If it has not passed,
  the function looks for an input with a sequence number that is not final.

  Checked claims:
  * `leads_isFinalTx`: the function decides `Final`.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus (lockTimeThreshold sequenceFinal)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Final Passed Rows InputAt TxAt more_rows
  next_room next_rows some_rows)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs a : Word} {m heap : Memory} {r u : Nat → Word}
  {f g : Flags} {height time : Nat}

/-- The function has returned the answer to `P`. -/
private abbrev Answered (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (P : Prop) :
    State → Prop :=
  Returned saved ⟨coreAMD64IsFinalTxBase, r, f, m, fs⟩ [(r 4 - 24#64, 24)] fun q _ =>
    P ∧ q 0 = 1#64 ∨ ¬P ∧ q 0 = 0#64

/-- The frame of the function. -/
private structure Frame (p : Permissions) (fs : Word) (r : Nat → Word) (m : Memory)
    (u : Nat → Word) (heap : Memory) : Prop where
  code : Linked p CoreBlockAMD64.image heap
  u4 : u 4 = r 4 - 24#64
  kept : Keeps [3, 5, 12, 13, 14, 15, 48] u r
  sg : readLE heap (r 4 - 16#64) 8 = readLE m (fs + 40#64) 8
  changes : Changes [(r 4 - 24#64, 24)] m heap

set_option maxRecDepth 65536 in
private theorem finish {P : Prop} (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 24))
    (top : Shown (reads p) 8 (r 4, 8)) (frame : Frame p fs r m u heap)
    (told : P ∧ u 1 = 1#64 ∨ ¬P ∧ u 1 = 0#64) :
    Leads p lib ⟨coreAMD64IsFinalTxBase + 89#64, u, g, heap, fs⟩ (Answered r f m fs P) := by
  obtain ⟨code, u4, kept, sg, changes⟩ := frame
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .isFinalTx
  x_run code'
  x_run code'
  x_return
  rcases told with ⟨yes, eq⟩ | ⟨no, eq⟩
  · exact .inl ⟨yes, by rw [eq]; rfl⟩
  · exact .inr ⟨no, by rw [eq]; rfl⟩

/-- The program compares a sequence number with the last one. -/
private theorem last_sequence (x : UInt32) : x.toBitVec = 4294967295#32 ↔ x = sequenceFinal := by
  rw [← UInt32.toBitVec_inj]
  rfl

set_option maxRecDepth 65536 in
/-- The loop over the inputs. -/
private theorem loop {P : Prop} {a : Word} {x : TxIn} {xs : List TxIn} (host : Host p lib fs)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 24)) (top : Shown (reads p) 8 (r 4, 8))
    {u : Nat → Word} {g : Flags} (frame : Frame p fs r m u heap)
    (rows : Rows (user p) (InputAt (user p)) 104 a (x :: xs) heap)
    (room : a.toNat + 104 * (x :: xs).length < 2 ^ 63) (u0 : u 0 = a)
    (u2 : u 2 = a + BitVec.ofNat 64 (104 * (x :: xs).length)) (u1 : u 1 = 1#64)
    (rule : P ↔ ∀ y ∈ x :: xs, y.sequence = sequenceFinal) :
    Leads p lib ⟨coreAMD64IsFinalTxBase + 81#64, u, g, heap, fs⟩ (Answered r f m fs P) := by
  have ⟨shown, fixed⟩ := rows.1.record
  change Shown (reads p) 8 (a, 104) at shown
  have number := rows.1.sequence
  have ⟨code, u4, kept, sg, changes⟩ := frame
  have code' := code .isFinalTx
  x_run code' 89 72
  simp only [last_sequence]
  refine leads_branch (fun final => ?_) fun other => ?_
  · x_run code' 112 81
    refine leads_branch (fun last => ?_) fun more => ?_
    · obtain rfl : xs = [] := by
        cases xs with
        | nil => rfl
        | cons y xs => exact absurd last (more_rows (by decide) room)
      x_run code' 89
      refine finish host link df stack top ?_ (.inl ⟨rule.mpr (by simpa using final), ?_⟩)
      · constructor <;> x_fact
      · x_fact
    · cases xs with
      | nil => exact absurd rfl more
      | cons y xs =>
        refine loop host link df stack top ?_ rows.2 (next_room room) ?_ ?_ ?_
          (rule.trans (by simp [final]))
        · constructor <;> x_fact
        · x_fact
        · x_fact
          exact next_rows
        · x_fact
  · x_run code' 89
    refine finish host link df stack top ?_ (.inr ⟨fun yes => other (rule.mp yes x (.head _)), ?_⟩)
    · constructor <;> x_fact
    · x_fact
termination_by xs.length

set_option maxRecDepth 65536 in
/-- `IsFinalTx` decides whether the transaction at RDI may be in a block with the height ESI and the
time RDX. -/
theorem leads_isFinalTx {tx : Tx} (host : Host p lib fs) (code : Linked p CoreBlockAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 24)) (top : Shown (reads p) 8 (r 4, 8))
    (object : TxAt (user p) (r 7) tx m) (r6 : (r 6).setWidth 32 = BitVec.ofNat 32 height)
    (low : height < 2 ^ 31) (r2 : r 2 = BitVec.ofNat 64 time) (early : time < 2 ^ 32) :
    Leads p lib ⟨coreAMD64IsFinalTxBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64IsFinalTxBase, r, f, m, fs⟩ [(r 4 - 24#64, 24)] fun q _ =>
        Final tx.body height time ∧ q 0 = 1#64 ∨ ¬Final tx.body height time ∧ q 0 = 0#64) := by
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .isFinalTx
  obtain ⟨⟨shown, fixed⟩, ⟨_, start, first, last, room, rows⟩, _, _, _, lock, _, _, _⟩ := object
  change Shown (reads p) 8 (r 7, 128) at shown
  change Fixed (writes p) (r 7, 128) at fixed
  have fits := tx.body.lockTime.toBitVec.isLt
  x_run code' 89
  refine leads_branch (fun none => ?_) fun some => ?_
  · refine finish host link df stack top ?_ (.inl ⟨.inl (.inl ?_), ?_⟩)
    · constructor <;> x_fact
    · exact UInt32.toBitVec_inj.mp none
    · x_fact
  have limit : (if tx.body.lockTime.toBitVec.toNat < 500000000 then
      ((r 6).setWidth 32).signExtend 64 else BitVec.ofNat 64 time) = BitVec.ofNat 64
        (if tx.body.lockTime.toBitVec.toNat < lockTimeThreshold then height else time) := by
    rw [r6, signed_small low, apply_ite (BitVec.ofNat 64)]
    rfl
  have value : (tx.body.lockTime.toBitVec.setWidth 64).toInt =
      tx.body.lockTime.toBitVec.toNat := by
    rw [BitVec.toInt_setWidth, Int.bmod_eq_of_le (by omega) (by omega)]
  have least : (if tx.body.lockTime.toBitVec.toNat < lockTimeThreshold then height else time) <
      2 ^ 63 := by split <;> omega
  x_run code' 58
  simp only [limit, value, toInt_small least, Int.ofNat_lt]
  refine leads_branch (fun early => ?_) fun late => ?_
  · refine finish host link df stack top ?_ (.inl ⟨.inl (.inr early), ?_⟩)
    · constructor <;> x_fact
    · x_fact
  have rule : Final tx.body height time ↔ ∀ x ∈ tx.body.inputs.val, x.sequence = sequenceFinal := by
    rw [Final, Passed, or_iff_right]
    rintro (none | early)
    · exact some (congrArg UInt32.toBitVec none)
    · exact late early
  generalize tx.body.inputs.val = xs at last room rows rule
  x_run code' 89 81
  refine leads_branch (fun none => ?_) fun more => ?_
  · obtain rfl : xs = [] := by
      cases xs with
      | nil => rfl
      | cons x xs => exact absurd none (some_rows (by decide) room)
    x_run code' 89
    refine finish host link df stack top ?_ (.inl ⟨rule.mpr nofun, ?_⟩)
    · constructor <;> x_fact
    · x_fact
  · cases xs with
    | nil => exact absurd (BitVec.add_zero start) more
    | cons x xs =>
      refine loop host link df stack top ?_ rows room ?_ ?_ ?_ rule
      · constructor <;> x_fact
      all_goals x_fact

end BtcLean.Impl.ISA.X86.Chain
