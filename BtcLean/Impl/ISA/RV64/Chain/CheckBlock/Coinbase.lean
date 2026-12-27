import BtcLean.Impl.ISA.RV64.Chain.BlockLeaves
import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Reject
import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Scan
import BtcLean.Impl.ISA.RV64.Chain.IsCoinBase

/-!
  # The coinbase of a block in CheckBlock of Core on RV64

  Checked claims:
  * `later`: the loop decides whether a later transaction is a coinbase.
  * `coinbase`: the function goes on if exactly the first transaction is a coinbase.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u q : Nat → Word} {cell a : Word} {params : PowParams} {b : BtcLean.Block} {c i n : Nat}
  {tx : Tx} {post : State → Prop}

/-- The registers that the loop leaves alone. -/
abbrev laterKept : List Nat := [2, 3, 4, 8, 9, 10, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- The registers that hold the frame and the transactions. -/
abbrev stageKept : List Nat := [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- The coinbase test of one transaction. -/
def Tested (tx : Tx) (u : Nat → Word) (heap : Memory) (t : State) : Prop :=
  t.mem = heap ∧ Keeps laterKept t.regs u ∧
    (t.pc = coreRV64CheckBlockBase + 428#64 ∧ ¬tx.Coinbase ∧ t.regs 13 = u 13 ∨
      t.pc = Fault.multiple.base ∧ tx.Coinbase)

set_option maxRecDepth 65536 in
/-- The coinbase test of a later transaction. -/
theorem tested (code : Linked p CoreBlockRV64.image heap) (ref : TxRefAt p a tx heap)
    (place : u 15 <<< 4 + u 22 = a) (u10 : u 10 = 104#64)
    (u16 : u 16 = 18446744073709551615#64) :
    Leads p lib ⟨coreRV64CheckBlockBase + 446#64, u, heap⟩ (Tested tx u heap) := by
  obtain ⟨⟨shown, fixed⟩, d, ptr, object⟩ := ref
  obtain ⟨⟨shown', fixed'⟩, start, first, last, room, rows⟩ := object.inputs
  have shape := coinbase_iff tx
  generalize tx.body.inputs.val = xs at *
  have code' := code .checkBlock
  rv_run code' 450
  rw [place]
  rv_run code' 428 494
  rw [add_sub_cancel_word]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have one : xs.length = 1 := by
      have := congrArg BitVec.toNat yes
      rw [toNat_small (by omega), toNat_small (by decide)] at this
      omega
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp one
    obtain ⟨row, _⟩ := rows
    obtain ⟨shown', fixed'⟩ := row.record
    rv_run code' 494
    refine (scan (b := start) code shown' fixed' (by rv_fact) (by rv_fact)).bind ?_
    rintro ⟨_, q, _⟩ ⟨same, keeps, h⟩
    dsimp only at same keeps h
    subst same
    have q16 : q 16 = 18446744073709551615#64 := by rv_fact
    have q11 : q 11 = start := by rv_fact
    have q13 : q 13 = u 13 := by rv_fact
    have kept : Keeps laterKept q u := by
      clear u10 u16 q11 q13 q16
      rv_keeps
    have still (v : Word) : Keeps laterKept (Btcd.RiscV.put q 15 v) u := by
      clear u10 u16 q11 q13 q16
      rv_keeps
    rcases h with ⟨rfl, some⟩ | ⟨rfl, zero⟩
    · refine .done ⟨rfl, kept, .inl ⟨rfl, ?_, q13⟩⟩
      rw [shape]
      rintro ⟨y, one, isNull⟩
      cases one
      exact some ((null_iff row).mpr isNull).1
    rv_run code' 428 510
    refine leads_branch (fun yes => ?_) fun no => ?_
    · exact .done ⟨rfl, still _, .inr ⟨rfl, shape.mpr ⟨x, rfl,
        (null_iff row).mp ⟨zero, (all_ones _ _).mp yes⟩⟩⟩⟩
    · refine .done ⟨rfl, still _, .inl ⟨rfl, ?_, by rv_fact⟩⟩
      rw [shape]
      rintro ⟨y, one, isNull⟩
      cases one
      exact no ((all_ones _ _).mpr ((null_iff row).mpr isNull).2)
  · refine .done ⟨rfl, ?_, .inl ⟨rfl, ?_, by rv_fact⟩⟩
    · clear u10 u16
      rv_keeps
    · rw [shape]
      rintro ⟨x, rfl, _⟩
      exact no rfl

/-- A small number is the extension of its lower half. -/
theorem sign_low {k : Nat} (small : k < 2 ^ 31) :
    ((BitVec.ofNat 64 k).setWidth 32).signExtend 64 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), toInt_small (by omega), BitVec.toInt_eq_toNat_cond,
    BitVec.toNat_setWidth, toNat_small (by omega), Nat.mod_eq_of_lt (by omega)]
  split <;> omega

/-- So is the number that the shifts leave. -/
theorem shift_low {k : Nat} (small : k < 2 ^ 32) :
    BitVec.ofNat 64 k <<< 32 >>> 32 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, toNat_small (by omega), Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The loop over the later transactions. -/
def Others (P : Prop) (u : Nat → Word) (heap : Memory) (t : State) : Prop :=
  t.mem = heap ∧ Keeps laterKept t.regs u ∧
    (t.pc = coreRV64CheckBlockBase + 636#64 ∧ P ∨ t.pc = Fault.multiple.base ∧ ¬P)

set_option maxRecDepth 65536 in
/-- The step to the next transaction. -/
theorem next_place (code : Linked p CoreBlockRV64.image heap) (small : n < 2 ^ 31) (lt : i < n)
    (u13 : u 13 = BitVec.ofNat 64 i) (u26 : u 26 = BitVec.ofNat 64 n) :
    Leads p lib ⟨coreRV64CheckBlockBase + 428#64, u, heap⟩ fun t => t.mem = heap ∧
      Keeps laterKept t.regs u ∧ t.pc = (if n = i + 1 then coreRV64CheckBlockBase + 636#64
        else coreRV64CheckBlockBase + 446#64) ∧ t.regs 13 = BitVec.ofNat 64 (i + 1) ∧
        t.regs 15 = BitVec.ofNat 64 (i + 1) := by
  have code' := code .checkBlock
  rv_run code' 446 636
  have kept (v w x : Word) : Keeps laterKept
      (Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put u 15 v) 14 w) 13 x) u := by
    clear u13 u26
    rv_keeps
  rw [show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) from (BitVec.ofNat_add ..).symm,
    sign_low (by omega), shift_low (by omega), toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · rw [ite_eq_left (by omega)]
    exact .done ⟨rfl, kept _ _ _, rfl, rfl, rfl⟩
  · rw [ite_eq_right (by omega)]
    exact .done ⟨rfl, kept _ _ _, rfl, rfl, rfl⟩

/-- The loop over the later transactions decides whether one of them is a coinbase. -/
theorem others {xs : List Tx} {start : Word} (code : Linked p CoreBlockRV64.image heap)
    (rows : Rows p (TxRefAt p) 16 a (tx :: xs) heap) (count : n = i + (xs.length + 1))
    (small : n < 2 ^ 31) (place : a = start + BitVec.ofNat 64 (16 * i))
    (u10 : u 10 = 104#64) (u16 : u 16 = 18446744073709551615#64) (u22 : u 22 = start)
    (u26 : u 26 = BitVec.ofNat 64 n) (u13 : u 13 = BitVec.ofNat 64 i)
    (u15 : u 15 = BitVec.ofNat 64 i) :
    Leads p lib ⟨coreRV64CheckBlockBase + 446#64, u, heap⟩
      (Others (∀ y ∈ tx :: xs, ¬y.Coinbase) u heap) := by
  have round {tx : Tx} {xs : List Tx} {a : Word} {i : Nat} {u : Nat → Word}
      (rows : Rows p (TxRefAt p) 16 a (tx :: xs) heap) (count : n = i + (xs.length + 1))
      (place : a = start + BitVec.ofNat 64 (16 * i))
      (u10 : u 10 = 104#64) (u16 : u 16 = 18446744073709551615#64) (u22 : u 22 = start)
      (u26 : u 26 = BitVec.ofNat 64 n) (u13 : u 13 = BitVec.ofNat 64 i)
      (u15 : u 15 = BitVec.ofNat 64 i) :
      Leads p lib ⟨coreRV64CheckBlockBase + 446#64, u, heap⟩ fun t => t.mem = heap ∧
        Keeps laterKept t.regs u ∧ (t.pc = Fault.multiple.base ∧ tx.Coinbase ∨ ¬tx.Coinbase ∧
          t.pc = (if n = i + 1 then coreRV64CheckBlockBase + 636#64
            else coreRV64CheckBlockBase + 446#64) ∧ t.regs 13 = BitVec.ofNat 64 (i + 1) ∧
            t.regs 15 = BitVec.ofNat 64 (i + 1)) := by
    refine (tested code rows.1 (by
      rw [u15, u22, record_size (by omega), BitVec.add_comm, ← place]) u10 u16).bind ?_
    rintro ⟨_, q, _⟩ ⟨same, keeps, h⟩
    dsimp only at same keeps h
    subst same
    rcases h with ⟨rfl, other, q13⟩ | ⟨rfl, yes⟩
    · refine (next_place code small (by omega) (q13.trans u13)
        ((keeps 26 (by simp)).trans u26)).mono ?_
      rintro t ⟨same, more, h⟩
      exact ⟨same, keeps_after more keeps, .inr ⟨other, h⟩⟩
    · exact .done ⟨rfl, keeps, .inl ⟨rfl, yes⟩⟩
  induction xs generalizing tx a i u with
  | nil =>
    refine (round rows count place u10 u16 u22 u26 u13 u15).mono ?_
    rintro t ⟨same, keeps, h⟩
    refine ⟨same, keeps, ?_⟩
    rw [ite_eq_left (by simpa using count)] at h
    rcases h with ⟨pc, yes⟩ | ⟨other, pc, _⟩
    · exact .inr ⟨pc, by simpa using yes⟩
    · exact .inl ⟨pc, by simpa using other⟩
  | cons y ys ih =>
    refine (round rows count place u10 u16 u22 u26 u13 u15).bind ?_
    rintro ⟨_, w, _⟩ ⟨same, keeps, h⟩
    dsimp only at same keeps h
    subst same
    rcases h with ⟨rfl, yes⟩ | ⟨other, pc, w13, w15⟩
    · exact .done ⟨rfl, keeps, .inr ⟨rfl, fun all => all tx (.head _) yes⟩⟩
    rw [ite_eq_right (by rw [count, List.length_cons]; omega)] at pc
    subst pc
    refine (ih (i := i + 1) rows.2 (by rw [count, List.length_cons]; omega) ?_
      ((keeps 10 (by simp)).trans u10) ((keeps 16 (by simp)).trans u16)
      ((keeps 22 (by simp)).trans u22) ((keeps 26 (by simp)).trans u26) w13 w15).mono ?_
    · rw [place, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
    · rintro t ⟨same, last, h⟩
      refine ⟨same, keeps_after last keeps, ?_⟩
      rw [show (∀ z ∈ tx :: y :: ys, ¬z.Coinbase) ↔ ∀ z ∈ y :: ys, ¬z.Coinbase by
        rw [List.forall_mem_cons, and_iff_right other]]
      exact h

set_option maxRecDepth 65536 in
/-- The test of the coinbase. -/
theorem coinbase (site : Site p H params b r m) (stage : Stage p lib H cell c r m u heap)
    (wish : Wish r u) (ends : Ends r m b.txs.val.length u heap) (fits : b.LengthWithinLimits)
    (missing : ∀ u heap, Stage p lib H cell c r m u heap → ¬b.FirstIsCoinbase →
      Leads p lib ⟨Fault.missing.base, u, heap⟩ post)
    (multiple : ∀ u heap, Stage p lib H cell c r m u heap → ¬b.NoLaterCoinbase →
      Leads p lib ⟨Fault.multiple.base, u, heap⟩ post)
    (next : ∀ u heap, Stage p lib H cell c r m u heap → Wish r u →
      Ends r m b.txs.val.length u heap → b.FirstIsCoinbase → b.NoLaterCoinbase →
      Leads p lib ⟨coreRV64CheckBlockBase + 636#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64CheckBlockBase + 400#64, u, heap⟩ post := by
  have store (S : List (Word × Nat)) (mid : Memory) := stage.store (S := S) (mid := mid)
    site.stackTaken site.stateGap
  have stack := site.stack
  obtain ⟨some, fits, _⟩ := fits
  simp only [witnessScaleFactor, maxBlockWeight] at fits
  obtain ⟨⟨shown, fixed⟩, start, first, last, room, rows⟩ := site.txs
  unfold Block.FirstIsCoinbase at missing next
  unfold Block.NoLaterCoinbase at multiple next
  generalize b.txs.val = xs at *
  obtain ⟨tx, xs, rfl⟩ := List.exists_cons_of_ne_nil some
  dsimp only at missing next
  simp only [List.drop_succ_cons, List.drop_zero] at multiple next
  obtain ⟨saved, ⟨u2, u9, u20, kept⟩, later, step, fresh⟩ := stage
  obtain ⟨u8, u18, u19⟩ := wish
  obtain ⟨u22, u21, u26, u27, begin_⟩ := ends
  replace rows := rows.frozen later
  obtain ⟨⟨shown', fixed'⟩, d, ptr, object⟩ := rows.1
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩ := saved
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have code' := code .checkBlock
  have u22' := u22.trans first
  rv_run code'
  rv_call (leads_isCoinBase (tx := tx) host code) with q out changes q10
  have step := store [(r 2 - 400#64, 32)] out (by region) (by simpa using by region)
  have saved : Saved p lib cell r out := by constructor <;> rv_fact
  have now : Stage p lib H cell c r m q out ∧ Wish r q ∧
      Ends r m (tx :: xs).length q out := by
    refine ⟨⟨saved, ?_, by assumption, step.1, step.2⟩, ?_, ?_⟩
    · constructor
      case kept => rv_keeps
      all_goals rv_fact
    · constructor <;> rv_fact
    · constructor <;> rv_fact
  have code' := saved.code .checkBlock
  have q22 : q 22 = start := by rv_fact
  have q27 : q 27 = BitVec.ofNat 64 (16 * (tx :: xs).length) := by rv_fact
  have q26 : q 26 = BitVec.ofNat 64 (tx :: xs).length := by rv_fact
  clear * - now rows code' missing multiple next q10 q22 q26 q27 saved room fits
  have move (w : Nat → Word) (all : Keeps stageKept w q) :
      Stage p lib H cell c r m w out ∧ Wish r w ∧ Ends r m (tx :: xs).length w out := by
    clear q10 q22 q26 q27
    obtain ⟨⟨saved, ⟨u2, u9, u20, kept⟩, later, step, fresh⟩, ⟨u8, u18, u19⟩,
      ⟨u22, u21, u26, u27, begin_⟩⟩ := now
    refine ⟨⟨saved, ?_, later, step, fresh⟩, ?_, ?_⟩
    · constructor
      case kept => rv_keeps
      all_goals rv_fact
    · constructor <;> rv_fact
    · constructor <;> rv_fact
  by_cases one : tx.Coinbase
  · rw [ite_eq_left one] at q10
    rv_run code' 446 636
    rv_run code' 446 636
    have kept (v w x y z : Word) : Keeps stageKept (Btcd.RiscV.put (Btcd.RiscV.put
        (Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put q 16 v) 15 w) 14 x) 13 y) 10 z) q := by
      clear q10 q22 q26 q27
      rv_keeps
    rw [toNat_small (by omega)]
    refine leads_branch (fun more => ?_) fun none => ?_
    · cases xs with
      | nil => exact absurd more (Nat.lt_irrefl 16)
      | cons y ys =>
        refine (others (i := 1) (start := start) (n := (tx :: y :: ys).length) saved.code rows.2
          (by simp only [List.length_cons]; omega) (by omega) rfl (by rv_fact) (by rv_fact)
          (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)).bind ?_
        rintro ⟨_, w, _⟩ ⟨same, keeps, h⟩
        dsimp only at same keeps h
        subst same
        obtain ⟨stage, wish, ends⟩ := move w (keeps_after (fun x mem => keeps x (by
          revert x; decide)) (kept _ _ _ _ _))
        rcases h with ⟨rfl, all⟩ | ⟨rfl, no⟩
        · exact next _ _ stage wish ends one all
        · exact multiple _ _ stage no
    · obtain rfl : xs = [] := by
        rw [List.length_cons] at none
        exact List.eq_nil_of_length_eq_zero (by omega)
      rv_run code' 636
      obtain ⟨stage, wish, ends⟩ := move _ (kept 18446744073709551615#64 1#64 16#64 1#64
        104#64)
      exact next _ _ stage wish ends one (by simp)
  · rw [ite_eq_right one] at q10
    rv_run code' 574
    exact missing _ out now.1 one

end BtcLean.Impl.ISA.RV64.Chain.CheckBlock
