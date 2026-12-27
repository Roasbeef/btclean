import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Coinbase
import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Size
import BtcLean.Impl.ISA.X86.Chain.TxNull

/-!
  # The later transactions of a block in CheckBlock of Core on x86-64

  Only the first transaction of a block can be a coinbase.

  Checked claims:
  * `scan`: the search for a nonzero byte of a hash decides whether the hash is zero.
  * `tested`: the code decides whether one transaction is a coinbase.
  * `others`: the loop decides whether a later transaction is a coinbase.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (TxRefAt Rows TxAt null_iff coinbase_iff zeros_four record_size
  add_sub_cancel_word)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {heap : Memory} {r u : Nat → Word} {fs a b : Word}
  {tx : Tx} {g : Flags} {i n : Nat}

set_option maxRecDepth 65536 in
/-- One round of the search. -/
theorem scanRound {i : Nat} {u q : Nat → Word} {heap : Memory}
    (now : TxScanning p CoreBlockAMD64.image 2 b i u q heap) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 647#64, q, g, heap, fs⟩
      (TxScanStep p CoreBlockAMD64.image 2 (coreAMD64CheckBlockBase + 647#64)
        (coreAMD64CheckBlockBase + 657#64) (coreAMD64CheckBlockBase + 544#64) b fs i u heap) := by
  scan_round .checkBlock 2 647 652 544 657

/-- The search for a nonzero byte of a hash. -/
theorem scan {u : Nat → Word} {heap : Memory} (code : Linked p CoreBlockAMD64.image heap)
    (shown : Shown (reads p) 8 (b, 104)) (u2 : u 2 = b + 32#64) (u0 : u 0 = b) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 647#64, u, g, heap, fs⟩
      (TxScanned (coreAMD64CheckBlockBase + 657#64) (coreAMD64CheckBlockBase + 544#64)
        b fs u heap) :=
  txScan (fun _ _ _ now => scanRound now) (i := 0) (k := 8) rfl
    ⟨code, shown, by decide, u2, u0.trans (BitVec.add_zero b).symm, fun _ _ => rfl,
      fun _ no => absurd no (Nat.not_lt_zero _)⟩

/-- The registers that the loop leaves alone. -/
abbrev othersKept : List Nat := [3, 4, 5, 7, 12, 13, 14, 15, 48]

/-- The coinbase test of one transaction. -/
def Tested (tx : Tx) (fs : Word) (u : Nat → Word) (heap : Memory) (t : State) : Prop :=
  t.mem = heap ∧ t.fsBase = fs ∧ Keeps othersKept t.regs u ∧
    (t.pc = coreAMD64CheckBlockBase + 544#64 ∧ ¬tx.Coinbase ∧ t.regs 1 = u 1 ∨
      t.pc = faultBase .multiple ∧ tx.Coinbase)

set_option maxRecDepth 65536 in
/-- The coinbase test of a later transaction. -/
theorem tested {start : Word} (code : Linked p CoreBlockAMD64.image heap)
    (ref : TxRefAt (user p) a tx heap) (place : start + u 0 <<< 4 = a)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 16744#64, 16744)) (u4 : u 4 = r 4 - 344#64)
    (first : readLE heap (r 4 - 336#64) 8 = start) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 564#64, u, g, heap, fs⟩ (Tested tx fs u heap) := by
  obtain ⟨⟨shown, fixed⟩, d, ptr, object⟩ := ref
  change Shown (reads p) 8 _ at shown
  change Fixed (writes p) _ at fixed
  obtain ⟨header, start', first', last, room, rows⟩ := object.inputs
  obtain ⟨shown', fixed'⟩ := header.user
  have shape := coinbase_iff tx
  generalize tx.body.inputs.val = xs at *
  have code' := code .checkBlock
  subst place
  x_run code' 544 593
  rw [add_sub_cancel_word]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have one : xs.length = 1 := by
      have := congrArg BitVec.toNat yes
      rw [toNat_small (by omega), toNat_small (by decide)] at this
      omega
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp one
    obtain ⟨row, _⟩ := rows
    obtain ⟨shown', fixed'⟩ := row.record.user
    x_run code' 647
    refine (scan (b := start') code shown' (by x_fact) (by x_fact)).bind ?_
    rintro ⟨_, q, g, _, _⟩ ⟨same, tls, keeps, h⟩
    dsimp only at same tls keeps h
    subst same tls
    have q6 : q 6 = start' := by x_fact
    have q1 : q 1 = u 1 := by x_fact
    have kept : Keeps othersKept q u := by
      clear u4 q6 q1
      x_keeps
    clear keeps
    rcases h with ⟨rfl, some⟩ | ⟨rfl, zero, _⟩
    · refine .done ⟨rfl, rfl, kept, .inl ⟨rfl, ?_, q1⟩⟩
      rw [shape]
      rintro ⟨y, one, isNull⟩
      cases one
      exact some ((null_iff row).mpr isNull).1
    x_run code' 544 663
    simp only [ones_four]
    refine leads_branch (fun yes => ?_) fun no => ?_
    · exact .done ⟨rfl, rfl, kept, .inr ⟨rfl, shape.mpr ⟨x, rfl, (null_iff row).mp ⟨zero, yes⟩⟩⟩⟩
    · refine .done ⟨rfl, rfl, kept, .inl ⟨rfl, ?_, q1⟩⟩
      rw [shape]
      rintro ⟨y, one, isNull⟩
      cases one
      exact no ((null_iff row).mpr isNull).2
  · refine .done ⟨rfl, rfl, ?_, .inl ⟨rfl, ?_, by x_fact⟩⟩
    · clear u4
      x_keeps
    · rw [shape]
      rintro ⟨x, rfl, _⟩
      exact no rfl

/-- The end of the loop over the later transactions. -/
def Others (P : Prop) (fs : Word) (u : Nat → Word) (heap : Memory) (t : State) : Prop :=
  t.mem = heap ∧ t.fsBase = fs ∧ Keeps othersKept t.regs u ∧
    (t.pc = coreAMD64CheckBlockBase + 970#64 ∧ P ∨ t.pc = faultBase .multiple ∧ ¬P)

set_option maxRecDepth 65536 in
/-- The step to the next transaction. -/
theorem next_place (code : Linked p CoreBlockAMD64.image heap)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 16744#64, 16744)) (u4 : u 4 = r 4 - 344#64)
    (count : readLE heap (r 4 - 320#64) 8 = BitVec.ofNat 64 n) (small : n < 2 ^ 31) (lt : i < n)
    (u1 : u 1 = BitVec.ofNat 64 i) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 544#64, u, g, heap, fs⟩ fun t => t.mem = heap ∧
      t.fsBase = fs ∧ Keeps othersKept t.regs u ∧
      t.pc = (if n = i + 1 then coreAMD64CheckBlockBase + 970#64
        else coreAMD64CheckBlockBase + 564#64) ∧ t.regs 1 = BitVec.ofNat 64 (i + 1) ∧
        t.regs 0 = BitVec.ofNat 64 (i + 1) := by
  have code' := code .checkBlock
  have low : ((BitVec.ofNat 64 i + 1#64).setWidth 32).setWidth 64 = BitVec.ofNat 64 (i + 1) := by
    bv_omega
  have value : ((BitVec.ofNat 64 i + 1#64).setWidth 32).toNat = i + 1 := by
    rw [← BitVec.ofNat_add]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  x_run code' 564 970
  simp only [low, value]
  rw [toNat_small (by omega)]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · rw [ite_eq_left (by omega)]
    refine .done ⟨rfl, rfl, ?_, rfl, by x_fact, by x_fact⟩
    clear u4 u1
    x_keeps
  · rw [ite_eq_right (by omega)]
    refine .done ⟨rfl, rfl, ?_, rfl, by x_fact, by x_fact⟩
    clear u4 u1
    x_keeps

/-- The loop over the later transactions decides whether one of them is a coinbase. -/
theorem others {xs : List Tx} {start : Word} (code : Linked p CoreBlockAMD64.image heap)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 16744#64, 16744))
    (first : readLE heap (r 4 - 336#64) 8 = start)
    (size : readLE heap (r 4 - 320#64) 8 = BitVec.ofNat 64 n)
    (rows : Rows (user p) (TxRefAt (user p)) 16 a (tx :: xs) heap)
    (count : n = i + (xs.length + 1)) (small : n < 2 ^ 31)
    (place : a = start + BitVec.ofNat 64 (16 * i)) (u4 : u 4 = r 4 - 344#64)
    (u1 : u 1 = BitVec.ofNat 64 i) (u0 : u 0 = BitVec.ofNat 64 i) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 564#64, u, g, heap, fs⟩
      (Others (∀ y ∈ tx :: xs, ¬y.Coinbase) fs u heap) := by
  have round {tx : Tx} {xs : List Tx} {a : Word} {i : Nat} {u : Nat → Word} {g : Flags}
      (rows : Rows (user p) (TxRefAt (user p)) 16 a (tx :: xs) heap)
      (count : n = i + (xs.length + 1)) (place : a = start + BitVec.ofNat 64 (16 * i))
      (u4 : u 4 = r 4 - 344#64) (u1 : u 1 = BitVec.ofNat 64 i) (u0 : u 0 = BitVec.ofNat 64 i) :
      Leads p lib ⟨coreAMD64CheckBlockBase + 564#64, u, g, heap, fs⟩ fun t => t.mem = heap ∧
        t.fsBase = fs ∧ Keeps othersKept t.regs u ∧
        (t.pc = faultBase .multiple ∧ tx.Coinbase ∨ ¬tx.Coinbase ∧
          t.pc = (if n = i + 1 then coreAMD64CheckBlockBase + 970#64
            else coreAMD64CheckBlockBase + 564#64) ∧ t.regs 1 = BitVec.ofNat 64 (i + 1) ∧
            t.regs 0 = BitVec.ofNat 64 (i + 1)) := by
    refine (tested code rows.1 (by rw [u0, record_size (by omega), ← place]) stack u4
      first).bind ?_
    rintro ⟨_, q, _, _, _⟩ ⟨same, tls, keeps, h⟩
    dsimp only at same tls keeps h
    subst same tls
    rcases h with ⟨rfl, other, q1⟩ | ⟨rfl, yes⟩
    · refine (next_place code stack ((keeps 4 (by simp)).trans u4) size small (by omega)
        (q1.trans u1)).mono ?_
      rintro t ⟨same, tls, more, h⟩
      exact ⟨same, tls, fun n mem => (more n mem).trans (keeps n mem), .inr ⟨other, h⟩⟩
    · exact .done ⟨rfl, rfl, keeps, .inl ⟨rfl, yes⟩⟩
  induction xs generalizing tx a i u g with
  | nil =>
    refine (round rows count place u4 u1 u0).mono ?_
    rintro t ⟨same, tls, keeps, h⟩
    refine ⟨same, tls, keeps, ?_⟩
    rw [ite_eq_left (by simpa using count)] at h
    rcases h with ⟨pc, yes⟩ | ⟨other, pc, _⟩
    · exact .inr ⟨pc, by simpa using yes⟩
    · exact .inl ⟨pc, by simpa using other⟩
  | cons y ys ih =>
    refine (round rows count place u4 u1 u0).bind ?_
    rintro ⟨_, w, _, _, _⟩ ⟨same, tls, keeps, h⟩
    dsimp only at same tls keeps h
    subst same tls
    rcases h with ⟨rfl, yes⟩ | ⟨other, pc, w1, w0⟩
    · exact .done ⟨rfl, rfl, keeps, .inr ⟨rfl, fun all => all tx (.head _) yes⟩⟩
    rw [ite_eq_right (by rw [count, List.length_cons]; omega)] at pc
    subst pc
    refine (ih (i := i + 1) rows.2 (by rw [count, List.length_cons]; omega) ?_
      ((keeps 4 (by simp)).trans u4) w1 w0).mono ?_
    · rw [place, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
    · rintro t ⟨same, tls, last, h⟩
      refine ⟨same, tls, fun n mem => (last n mem).trans (keeps n mem), ?_⟩
      rw [show (∀ z ∈ tx :: y :: ys, ¬z.Coinbase) ↔ ∀ z ∈ y :: ys, ¬z.Coinbase by
        rw [List.forall_mem_cons, and_iff_right other]]
      exact h

end BtcLean.Impl.ISA.X86.Chain.CheckBlock
