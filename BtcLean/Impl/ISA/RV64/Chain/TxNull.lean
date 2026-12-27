import BtcLean.Impl.ISA.RV64.Chain.IsCoinBase
import BtcLean.Impl.ISA.RV64.Chain.LengthFrame
import BtcLean.Impl.ISA.RV64.Chain.TxRejected
import BtcLean.Impl.ISA.RV64.Chain.TxScan

/-!
  # The last checks of CheckTransaction in Core on RV64

  The script of a coinbase has 2 to 100 bytes. The inputs of other transactions do not
  spend the null outpoint.

  Checked claims:
  * `txNulls`: the loop comes to the rejection exactly if an input spends the null outpoint.
  * `txCoinbase`: the code before it separates the coinbase and tests the size of its script.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library}

/-- The registers that the last checks leave alone. -/
abbrev txNullKept : List Nat := [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- The end of the last checks. The next code is the deletion of the set or a rejection. -/
def TxNullDone (ok : Prop) (u : Nat → Word) (heap : Memory) (t : State) : Prop :=
  t.mem = heap ∧ Keeps txNullKept t.regs u ∧
    (t.pc = coreRV64CheckTransactionBase + 944#64 ∧ ok ∨
      ∃ c : TxFault, (c = .script ∨ c = .null) ∧ t.pc = c.base ∧ ¬ok)

/-- The end of the hash is behind its start. -/
theorem hash_rounds (b : Word) : (b + 32#64 - b).sshiftRight 2 = 8#64 := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rfl

/-- One round of the loop over the inputs. -/
def TxNullRound (b last : Word) (null : Prop) (u : Nat → Word) (heap : Memory) (t : State) :
    Prop :=
  t.mem = heap ∧ Keeps txNullKept t.regs u ∧
    (t.pc = TxFault.null.base ∧ null ∨
      t.pc = (if b + 104#64 = last then coreRV64CheckTransactionBase + 944#64
        else coreRV64CheckTransactionBase + 1138#64) ∧ ¬null ∧ t.regs 10 = last ∧
        t.regs 12 = b + 104#64 ∧ t.regs 11 = b + 104#64 + 32#64 ∧
        t.regs 16 = 18446744073709551615#64)

set_option maxRecDepth 65536 in
/-- The end of a round for an input that is not null. -/
theorem txNullNext {b last : Word} {null : Prop} {u q : Nat → Word} {heap : Memory}
    (code : Linked p CoreBlockRV64.image heap) (kept : Keeps txNullKept q u) (other : ¬null)
    (q10 : q 10 = last) (q11 : q 11 = b + 32#64) (q12 : q 12 = b)
    (q16 : q 16 = 18446744073709551615#64) :
    Leads p lib ⟨coreRV64CheckTransactionBase + 1200#64, q, heap⟩
      (TxNullRound b last null u heap) := by
  have code' := code .checkTransaction
  have kept (v w : Word) : Keeps txNullKept (Btcd.RiscV.put (Btcd.RiscV.put q 12 v) 11 w) u := by
    clear q10 q11 q12 q16
    rv_keeps
  rv_run code' 944 1138
  by_cases more : b + 104#64 = last
  · rw [ite_eq_left more]
    rv_run code' 944 1138
    refine .done ⟨rfl, kept _ _, .inr ⟨?_, other, q10, rfl, ?_, q16⟩⟩
    · rw [ite_eq_left more]
      rfl
    · rv_fact
  · rw [ite_eq_right more]
    refine .done ⟨rfl, kept _ _, .inr ⟨?_, other, q10, rfl, ?_, q16⟩⟩
    · rw [ite_eq_right more]
      rfl
    · rv_fact

set_option maxRecDepth 65536 in
/-- One round of the loop over the inputs. -/
theorem txNull {x : TxIn} {b last : Word} {u : Nat → Word} {heap : Memory}
    (code : Linked p CoreBlockRV64.image heap) (row : InputAt p b x heap) (u10 : u 10 = last)
    (u12 : u 12 = b) (u11 : u 11 = b + 32#64) (u16 : u 16 = 18446744073709551615#64) :
    Leads p lib ⟨coreRV64CheckTransactionBase + 1138#64, u, heap⟩
      (TxNullRound b last (x.prevout = .null) u heap) := by
  have code' := code .checkTransaction
  obtain ⟨shown, fixed⟩ := row.record
  rw [← null_iff row]
  rv_run code' 1190
  rw [hash_rounds]
  refine leads_branch (fun yes => absurd yes (by decide)) fun _ => ?_
  rv_run code' 1190
  refine (txScanEach (b := b) code shown fixed (by rv_fact) (by rv_fact) (by rv_fact)).bind ?_
  rintro ⟨_, q, _⟩ ⟨same, keeps, h⟩
  dsimp only at same keeps h
  subst same
  have q10 : q 10 = last := by rv_fact
  have q11 : q 11 = b + 32#64 := by rv_fact
  have q12 : q 12 = b := by rv_fact
  have q16 : q 16 = 18446744073709551615#64 := by rv_fact
  have kept : Keeps txNullKept q u := by
    clear q10 q11 q12 q16 u10 u11 u12 u16
    rv_keeps
  have still (v w x : Word) : Keeps txNullKept
      (Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put q 15 v) 14 w) 13 x) u := by
    clear q10 q11 q12 q16 u10 u11 u12 u16
    rv_keeps
  rcases h with ⟨rfl, some⟩ | ⟨rfl, zero, q15⟩
  · exact txNullNext code kept (fun null => some null.1) q10 q11 q12 q16
  · rv_run code' 1428
    rw [BitVec.sub_self]
    refine leads_branch (fun yes => absurd yes (by decide)) fun _ => ?_
    rv_run code' 1428
    rv_run code' 1428
    rv_run code' 1434 1200
    refine leads_branch (fun yes => ?_) fun no => ?_
    · exact .done ⟨rfl, still _ _ _, .inl ⟨rfl, zero, (all_ones _ _).mp yes⟩⟩
    · exact txNullNext code (still _ _ _) (fun null => no ((all_ones _ _).mpr null.2)) q10 q11 q12
        q16

/-- The loop over the inputs. -/
theorem txNulls {x : TxIn} {xs : List TxIn} {b last : Word} {u : Nat → Word} {heap : Memory}
    (code : Linked p CoreBlockRV64.image heap) (rows : Rows p (InputAt p) 104 b (x :: xs) heap)
    (room : b.toNat + 104 * (x :: xs).length < 2 ^ 63) (u10 : u 10 = last) (u12 : u 12 = b)
    (u11 : u 11 = b + 32#64) (u16 : u 16 = 18446744073709551615#64)
    (end_ : last = b + BitVec.ofNat 64 (104 * (x :: xs).length)) :
    Leads p lib ⟨coreRV64CheckTransactionBase + 1138#64, u, heap⟩
      (TxNullDone (∀ y ∈ x :: xs, y.prevout ≠ .null) u heap) := by
  refine (txNull code rows.1 u10 u12 u11 u16).bind ?_
  rintro ⟨_, q, _⟩ ⟨same, keeps, h⟩
  dsimp only at same keeps h
  subst same
  rcases h with ⟨rfl, null⟩ | ⟨rfl, other, q10, q12, q11, q16⟩
  · exact .done ⟨rfl, keeps, .inr ⟨.null, .inr rfl, rfl, fun all => all x (.head _) null⟩⟩
  cases xs with
  | nil =>
    rw [ite_eq_left (show b + 104#64 = last from end_.symm)]
    exact .done ⟨rfl, keeps, .inl ⟨rfl, by simpa using other⟩⟩
  | cons y xs =>
    rw [ite_eq_right fun eq => more_rows (by decide) room (end_.symm.trans eq.symm)]
    refine (txNulls code rows.2 (next_room room) q10 q12 q11 q16 (end_.trans ?_)).mono ?_
    · rw [BitVec.add_assoc]
      exact next_rows
    · rintro t ⟨same, kept, h⟩
      refine ⟨same, keeps_after kept keeps, ?_⟩
      rw [show (∀ z ∈ x :: y :: xs, z.prevout ≠ .null) ↔ ∀ z ∈ y :: xs, z.prevout ≠ .null by
        rw [List.forall_mem_cons, and_iff_right other]]
      exact h
termination_by xs.length

/-- The code subtracts 31 from the stored word and compares the result with 98. -/
theorem coinbase_size {w : Word} {n : Nat} (small : n < 2 ^ 31)
    (size : ((w + 18446744073709551587#64).setWidth 32).signExtend 64 = BitVec.ofNat 64 n) :
    (((w + 18446744073709551585#64).setWidth 32).signExtend 64).toNat ≤ 98 ↔
      2 ≤ n ∧ n ≤ 100 := by
  have shift : (w + 18446744073709551587#64).setWidth 32 =
      (w + 18446744073709551585#64).setWidth 32 + 2#32 := by bv_omega
  rw [shift] at size
  clear shift
  generalize (w + 18446744073709551585#64).setWidth 32 = z at size ⊢
  have value := congrArg BitVec.toInt size
  rw [BitVec.toInt_signExtend_of_le (by decide), toInt_small (by omega),
    BitVec.toInt_eq_toNat_cond, BitVec.toNat_add, show (2#32).toNat = 2 from rfl] at value
  have small := z.isLt
  have word : (z.signExtend 64).toInt = z.toInt := BitVec.toInt_signExtend_of_le (by decide)
  have wide := (z.signExtend 64).isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond] at word
  split at value <;> split at word <;> split at word <;> omega

set_option maxRecDepth 65536 in
/-- The start of the loop. -/
theorem txNullAll {xs : List TxIn} {b last : Word} {u : Nat → Word} {heap : Memory}
    (code : Linked p CoreBlockRV64.image heap) (rows : Rows p (InputAt p) 104 b xs heap)
    (room : b.toNat + 104 * xs.length < 2 ^ 63) (some : xs ≠ []) (u10 : u 10 = last)
    (u12 : u 12 = b) (end_ : last = b + BitVec.ofNat 64 (104 * xs.length)) :
    Leads p lib ⟨coreRV64CheckTransactionBase + 1128#64, u, heap⟩
      (TxNullDone (∀ y ∈ xs, y.prevout ≠ .null) u heap) := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil some
  have code' := code .checkTransaction
  have kept (v w : Word) : Keeps txNullKept (Btcd.RiscV.put (Btcd.RiscV.put u 16 v) 11 w) u := by
    clear u10 u12
    rv_keeps
  rv_run code' 1138
  refine leads_branch (fun yes => absurd (end_.symm.trans yes) (some_rows (by decide) room))
    fun _ => ?_
  refine (txNulls code rows room (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) end_).mono ?_
  rintro t ⟨same, keeps, h⟩
  exact ⟨same, keeps_after keeps (kept _ _), h⟩

set_option maxRecDepth 65536 in
/-- The coinbase test and the test of the script of a coinbase. The other transactions go
on to the loop. -/
theorem txCoinbase {tx : Tx} {r u : Nat → Word} {m heap : Memory}
    (code : Linked p CoreBlockRV64.image heap) (object : TxAt p (r 10) tx m)
    (later : Later p m heap) (some : tx.body.inputs.val ≠ []) (u9 : u 9 = r 10) :
    Leads p lib ⟨coreRV64CheckTransactionBase + 1116#64, u, heap⟩
      (TxNullDone (if tx.Coinbase then tx.FirstScriptSigSizeWithinCoinbaseBounds
        else tx.AllInputOutpointsNeNull) u heap) := by
  obtain ⟨⟨shown, fixed⟩, start, first, last, room, rows⟩ := object.inputs
  have code' := code .checkTransaction
  replace rows := rows.frozen later
  have both := fixed_copy later fixed
  have shape := coinbase_iff tx
  have null : tx.AllInputOutpointsNeNull ↔ ∀ y ∈ tx.body.inputs.val, y.prevout ≠ .null := by
    simp [Tx.AllInputOutpointsNeNull, TxBody.spends]
  have bounds (x : TxIn) (one : tx.body.inputs.val = [x]) :
      tx.FirstScriptSigSizeWithinCoinbaseBounds ↔ 2 ≤ x.scriptSig.code.val.length ∧
        x.scriptSig.code.val.length ≤ 100 := by
    unfold Tx.FirstScriptSigSizeWithinCoinbaseBounds
    rw [one]
    rfl
  generalize tx.body.inputs.val = xs at *
  have rest (q : Nat → Word) (kept : Keeps txNullKept q u) (no : ¬tx.Coinbase)
      (q10 : q 10 = start + BitVec.ofNat 64 (104 * xs.length)) (q12 : q 12 = start) :
      Leads p lib ⟨coreRV64CheckTransactionBase + 1128#64, q, heap⟩
        (TxNullDone (if tx.Coinbase then tx.FirstScriptSigSizeWithinCoinbaseBounds
          else tx.AllInputOutpointsNeNull) u heap) := by
    rw [ite_eq_right no, null]
    refine (txNullAll code rows room some q10 q12 rfl).mono ?_
    rintro t ⟨same, keeps, h⟩
    exact ⟨same, keeps_after keeps kept, h⟩
  rv_run code' 1214 1128
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have one : xs.length = 1 := one_row room yes
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp one
    obtain ⟨row, _⟩ := rows
    obtain ⟨shown', fixed'⟩ := row.record
    rv_run code' 1252
    refine (txScanFirst (b := start) code shown' fixed' (by rv_fact) (by rv_fact)).bind ?_
    rintro ⟨_, q, _⟩ ⟨same, keeps, h⟩
    dsimp only at same keeps h
    subst same
    have q10 : q 10 = start + BitVec.ofNat 64 (104 * [x].length) := by rv_fact
    have q12 : q 12 = start := by rv_fact
    have kept : Keeps txNullKept q u := by
      clear q10 q12 u9
      rv_keeps
    have still (v w : Word) : Keeps txNullKept (Btcd.RiscV.put (Btcd.RiscV.put q 15 v) 14 w) u := by
      clear q10 q12 u9
      rv_keeps
    rcases h with ⟨rfl, some⟩ | ⟨rfl, zero, q15⟩
    · refine rest _ kept ?_ q10 q12
      rw [shape]
      rintro ⟨y, one, isNull⟩
      cases one
      exact some ((null_iff row).mpr isNull).1
    rv_run code' 1128
    refine leads_branch (fun yes => ?_) fun no => ?_
    · have isNull := (null_iff row).mp ⟨zero, (all_ones _ _).mp yes⟩
      rw [ite_eq_left (shape.mpr ⟨x, rfl, isNull⟩), bounds x rfl]
      obtain ⟨v, stored, size⟩ := row.script.size
      have small := row.script.small
      generalize x.scriptSig.code.val.length = n at *
      rv_run code' 944 1288
      refine leads_branch (fun short => ?_) fun long => ?_
      · have value : (v.setWidth 32).signExtend 64 = BitVec.ofNat 64 n := by
          rcases size with ⟨value, _⟩ | ⟨more, _⟩
          · exact value
          · omega
        rw [value, toNat_small (by omega)] at short
        rw [value]
        rv_run code' 944 1288
        rw [toNat_small (by omega)]
        refine leads_branch (fun two => ?_) fun one => ?_
        · exact .done ⟨rfl, still _ _, .inl ⟨rfl, by omega, by omega⟩⟩
        · rv_run code' 1288
          exact .done ⟨rfl, still _ _, .inr ⟨.script, .inl rfl, rfl, by omega⟩⟩
      · have value : (((v.setWidth 32).signExtend 64 +
            18446744073709551587#64).setWidth 32).signExtend 64 = BitVec.ofNat 64 n := by
          rcases size with ⟨value, less⟩ | ⟨_, value⟩
          · rw [value, toNat_small (by omega)] at long
            exact absurd less long
          · exact value
        rv_run code' 944 1288
        refine leads_branch (fun fits => ?_) fun no => ?_
        · exact .done ⟨rfl, still _ _, .inl ⟨rfl, (coinbase_size small value).mp fits⟩⟩
        · exact .done ⟨rfl, still _ _, .inr ⟨.script, .inl rfl, rfl,
            fun fits => no ((coinbase_size small value).mpr fits)⟩⟩
    · refine rest _ (still _ _) ?_ q10 q12
      rw [shape]
      rintro ⟨y, one, isNull⟩
      cases one
      exact no ((all_ones _ _).mpr ((null_iff row).mpr isNull).2)
  · refine rest _ ?_ ?_ rfl rfl
    · clear u9
      rv_keeps
    · rw [shape]
      rintro ⟨x, rfl, _⟩
      exact no (by simp)

end BtcLean.Impl.ISA.RV64.Chain
