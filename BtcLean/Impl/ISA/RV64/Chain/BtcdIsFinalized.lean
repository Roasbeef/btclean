import BtcLean.Consensus.BlockFinality
import BtcLean.Impl.ISA.BlockImages.BtcdBlockContextRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdNode
import BtcLean.Impl.ISA.RV64.Chain.Go.BoxAt
import BtcLean.Impl.ISA.RV64.Chain.Go.HeaderAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.ParamsAt

/-!
  # btcd's IsFinalizedTransaction on RV64

  The function compares the lock time of a transaction with the height of a block
  or with a time. A transaction whose inputs all have the last sequence number is
  final at any time.

  Checked claims:
  * `finalAt_iff`: the function's rule is `isLockTimeSatisfied`.
  * `leads_isFinalized`: the function follows its rule.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules BtcLean.Consensus

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {tx : Tx} {height time : Nat}

/-- The transaction is final for this height and this time. -/
def FinalAt (tx : Tx) (height time : Nat) : Prop :=
  tx.body.lockTime.toNat = 0 ∨
    tx.body.lockTime.toNat < (if tx.body.lockTime.toNat < 500000000 then height else time) ∨
    ∀ x ∈ slots tx, x.input.sequence.toNat = 4294967295

/-- The rule of the consensus model. -/
theorem finalAt_iff {clock : LockTimeClock} {ctx : TxContext} :
    tx.body.isLockTimeSatisfied clock ctx = true ↔
      FinalAt tx ctx.height (ctx.timeFor clock) := by
  rw [TxBody.isLockTimeSatisfied_iff, TxBody.lockTimeSatisfied_iff_core, FinalAt]
  refine or_congr ?_ (or_congr .rfl ?_)
  · exact ⟨fun zero => congrArg UInt32.toNat zero, fun zero => UInt32.toNat_inj.mp zero⟩
  · rw [← slots_inputs]
    simp only [List.forall_mem_map]
    exact forall₂_congr fun x _ => UInt32.toNat_inj.symm

set_option maxRecDepth 65536 in
/-- The loop over the inputs. -/
private theorem leads_finalLoop {post : Btcd.RiscV.State → Prop}
    (code : Linked G.p BtcdBlockContextRV64.image m) (still : Still S.I S.start m) {n i : Nat}
    (small : n < 2 ^ 63) (xs : List SegwitInput) (count : i + xs.length = n)
    (len : r 5 = BitVec.ofNat 64 n) (index : r 7 = BitVec.ofNat 64 i)
    (rows : Pointers G S (InputAt G S) (r 6) xs)
    (next : ∀ q flag, (flag = true ↔ ∀ x ∈ xs, x.input.sequence.toNat = 4294967295) →
      q 10 = flagWord flag → Keeps [1, 2, 27] q r →
      Leads G.p G.lib ⟨r 1 &&& 18446744073709551614#64, q, m⟩ post) :
    Leads G.p G.lib ⟨0x2f3aa0#64, r, m⟩ post := by
  induction xs generalizing r i with
  | nil =>
    go_run
    rw [ite_eq_left ((count_le (by omega) (by omega)).mpr (by simpa using count.ge))]
    go_run
    exact next _ true (by simp) (by simp [readPut, flagWord]) (by rv_keeps)
  | cons x xs ih =>
    obtain ⟨shown, own, one, rest⟩ := rows
    have sequence := one.sequence
    have shown' := one.shown
    have own' := one.own
    rw [List.length_cons] at count
    go_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    go_run
    have last : BitVec.ofNat 64 x.input.sequence.toNat = 18446744073709551615#64 >>> 32 ↔
        x.input.sequence.toNat = 4294967295 := by
      have := x.input.sequence.toNat_lt
      rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact .rfl
    have both : (∀ y ∈ x :: xs, y.input.sequence.toNat = 4294967295) ↔
        BitVec.ofNat 64 x.input.sequence.toNat = 18446744073709551615#64 >>> 32 ∧
          ∀ y ∈ xs, y.input.sequence.toNat = 4294967295 := by
      rw [List.forall_mem_cons, last]
    refine leads_branch (fun yes => ?_) fun no => ?_
    · go_run 128
      refine ih (i := i + 1) (by omega) (by go_word) (by go_word)
        (by simpa only [↓readPut] using rest) fun u flag all value kept => ?_
      exact next u flag (all.trans ((and_iff_right yes).symm.trans both.symm)) value (by rv_keeps)
    · go_run
      exact next _ false (iff_of_false Bool.false_ne_true fun h => no (both.mp h).1)
        (by simp [readPut, flagWord]) (by rv_keeps)

private theorem unix_word (a : Nat) :
    18446744011573954816#64 + BitVec.ofNat 64 (a + epoch) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, epoch]
  omega

set_option maxRecDepth 65536 in
/-- IsFinalizedTransaction gets a transaction, a height and a time without a monotonic
clock reading. -/
theorem leads_isFinalized (code : Linked G.p BtcdBlockContextRV64.image m)
    (ready : Ready G S r m [(r 2 + 40#64, 8)] [] G.deep 0)
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 40#64, 8)) (at_ : BoxAt G S (r 10) tx)
    (level : r 11 = BitVec.ofNat 64 height) (low : height < 2 ^ 31) (wall : r 12 = 0#64)
    (seconds : r 13 = BitVec.ofNat 64 (time + epoch)) (soon : time < 2 ^ 62) :
    Leads G.p G.lib ⟨btcdRV64IsFinalizedBase, r, m⟩
      (Returned G ⟨btcdRV64IsFinalizedBase, r, m⟩ [(r 2 + 40#64, 8)] 0 fun q _ =>
        ∃ flag, q 10 = flagWord flag ∧ (flag = true ↔ FinalAt tx height time)) := by
  have shown := at_.shown
  have own := at_.own
  obtain ⟨shown', own', version, ins, inputs, outs, outputs, lockTime⟩ := at_.msg
  have insLen := ins.len
  simp only [BitVec.add_assoc, addLiterals] at insLen
  have lt := ins.small
  have short := tx.body.lockTime.toNat_lt
  go_leaf
  have skirts := now.skirts
  go_run
  have zero : BitVec.ofNat 64 tx.body.lockTime.toNat = 0#64 ↔ tx.body.lockTime.toNat = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact .rfl
  refine leads_branch (fun yes => ?_) fun no => ?_
  · go_run
    go_return
    exact ⟨true, rfl, iff_of_true rfl (.inl (zero.mp yes))⟩
  have finish (u : Nat → Word) (at5 : u 5 = readLE S.start (r 10) 8)
      (at6 : u 6 = BitVec.ofNat 64 tx.body.lockTime.toNat)
      (at7 : u 7 = BitVec.ofNat 64
        (if tx.body.lockTime.toNat < 500000000 then height else time))
      (kept : Keeps [1, 2, 27] u r) : Leads G.p G.lib
        ⟨0x2f3a7c#64, u, Btcd.RiscV.storeLE 8 m (r 2 + 40#64) (r 14)⟩
        (Returned G ⟨btcdRV64IsFinalizedBase, r, m⟩ [(r 2 + 40#64, 8)] 0 fun q _ =>
          ∃ flag, q 10 = flagWord flag ∧ (flag = true ↔ FinalAt tx height time)) := by
    have less : (BitVec.ofNat 64 tx.body.lockTime.toNat).toInt < (BitVec.ofNat 64
        (if tx.body.lockTime.toNat < 500000000 then height else time)).toInt ↔
          tx.body.lockTime.toNat <
            (if tx.body.lockTime.toNat < 500000000 then height else time) :=
      count_lt (by omega) (by split <;> omega)
    go_run
    refine leads_branch (fun yes => ?_) fun no' => ?_
    · go_run
      go_return
      exact ⟨true, rfl, iff_of_true rfl (.inr (.inl (less.mp yes)))⟩
    go_run 128
    refine leads_finalLoop code (now.stores (by region)).world.still (i := 0) lt (slots tx)
      (by omega) (by go_word) (by go_word)
      (by simpa only [↓readPut, readKnown] using inputs) fun q flag all value same => ?_
    simp only [↓readPut]
    go_return
    refine ⟨flag, rfl, all.trans ⟨fun h => .inr (.inr h), fun h => ?_⟩⟩
    rcases h with h | h | h
    · exact absurd (zero.mpr h) no
    · exact absurd (less.mpr h) no'
    · exact h
  go_run
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine leads_branch (fun high => ?_) fun small => ?_
  · go_run 92
    refine finish _ (by go_word) (by go_word) ?_ (by rv_keeps)
    simp only [↓readPut]
    rw [unix_word, ite_eq_right (by omega)]
  · go_run 92
    refine finish _ (by go_word) (by go_word) ?_ (by rv_keeps)
    simp only [↓readPut]
    rw [height_signed low, ite_eq_left (by omega)]

end BtcLean.Impl.ISA.RV64.Chain
