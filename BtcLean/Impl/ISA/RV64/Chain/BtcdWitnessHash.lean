import BtcLean.Impl.ISA.BlockImages.BtcdMerkleRV64
import BtcLean.Impl.ISA.BlockRules.Encoding
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.MessageLibrary
import BtcLean.Impl.ISA.RV64.Chain.TxState
import BtcLean.Impl.ISA.Symbolic.ByteStrings

/-!
  # The id with witnesses in btcd on RV64

  The method WitnessHash of wire.MsgTx looks for an input with a witness. If there
  is one, it hashes the whole serialization. Otherwise it hashes the message for the
  id, which is the same string.

  Checked claims:
  * `leads_wireWitnessHash`: the result is the id with witnesses.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {tx : Tx}

set_option maxRecDepth 65536 in
/-- The loop that looks for an input with a witness. -/
theorem leads_wireWitness {post : Btcd.RiscV.State → Prop}
    (code : Linked G.p BtcdMerkleRV64.image m) (still : Still S.I S.start m) {n : Nat}
    (small : n < 2 ^ 63) (xs : List SegwitInput) {i : Nat} (count : i + xs.length = n)
    (len : r 6 = BitVec.ofNat 64 n) (index : r 7 = BitVec.ofNat 64 i)
    (rows : Pointers G S (InputAt G S) (r 5) xs)
    (none : (xs.any fun s => !s.witness.val.isEmpty) = false →
      ∀ q, Keeps [1, 2, 10, 27] q r → Leads G.p G.lib ⟨0x2ad9b8#64, q, m⟩ post)
    (some : (xs.any fun s => !s.witness.val.isEmpty) = true →
      ∀ q, Keeps [1, 2, 10, 27] q r → Leads G.p G.lib ⟨0x2ad8fa#64, q, m⟩ post) :
    Leads G.p G.lib ⟨0x2ad8e8#64, r, m⟩ post := by
  induction xs generalizing r i with
  | nil =>
    obtain rfl : i = n := by simpa using count
    go_run
    rw [ite_eq_left le_rfl]
    exact none rfl _ (by rv_keeps)
  | cons x xs ih =>
    obtain ⟨shown, own, one, rest⟩ := rows
    have items := one.witness.len
    have short := one.witness.small
    have shown' := one.shown
    have own' := one.own
    simp only [BitVec.add_assoc, addLiterals] at items
    rw [List.length_cons] at count
    go_run
    rw [ite_eq_right (not_le.mpr ((count_lt (by omega) (by omega)).mpr (by omega)))]
    go_run
    rcases Nat.eq_zero_or_pos x.witness.val.length with zero | pos
    · rw [zero, ite_eq_left rfl]
      have empty : x.witness.val.isEmpty = true := by simpa using List.length_eq_zero_iff.mp zero
      simp only [List.any_cons, empty, Bool.not_true, Bool.false_or] at none some
      go_run 96
      exact ih (i := i + 1) (by omega) (by go_word) (by go_word)
        (by simpa only [↓readPut, readKnown] using rest)
        (fun h q kept => none h q (by rv_keeps)) (fun h q kept => some h q (by rv_keeps))
    · have full : x.witness.val.isEmpty = false := by
        simpa using List.length_pos_iff.mp pos
      rw [ite_eq_right (count_ne_zero (by omega) (by omega))]
      exact some (by simp [full]) _ (by rv_keeps)

set_option maxRecDepth 65536 in
/-- The method WitnessHash of a transaction. The result lies on the stack. -/
theorem leads_wireWitnessHash (msg : MessageLibrary G)
    (code : Linked G.p BtcdMerkleRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 32)] [] (G.deep + 96) G.fee)
    (slot : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 32)) (at_ : TxAt G S (r 10) tx) :
    Leads G.p G.lib ⟨btcdRV64WireWitnessHashBase, r, m⟩
      (Returned G ⟨btcdRV64WireWitnessHashBase, r, m⟩ [(r 2 + 8#64, 32)] G.fee fun _ heap =>
        Symbolic.Bytes heap (r 2 + 8#64) tx.wtxid.bytes) := by
  have shown := at_.shown
  have own := at_.own
  have len := at_.ins.len
  have lt := at_.ins.small
  have length : tx.wtxid.bytes.length = 32 := tx.wtxid.length_val
  simp only [BitVec.add_assoc, addLiterals] at len
  go_start 96
  go_run 36
  go_zero heap
  go_run 96
  refine leads_wireWitness code (now.stores (by region)).world.still lt (slots tx) (i := 0)
    (by omega) (by tx_fact) (by tx_fact)
    (by simpa only [↓readPut, readKnown] using at_.inputs) (fun no w kept => ?_)
    fun yes w kept => ?_
  all_goals
    have w2 := (kept 2 (by simp)).trans (by tx_fact : _ = r 2 + 18446744073709551520#64)
    have w10 := (kept 10 (by simp)).trans (by tx_fact : _ = r 10)
    have w27 := (kept 27 (by simp)).trans (by tx_fact : _ = G.thread)
    go_run
    refine leads_have (fun heap => Message G S heap [(r 2 + 18446744073709551600#64, 16)]
      (r 2 + 18446744073709551600#64) (Serialize.Codec.encode tx)) ?_ fun value => ?_
  · rw [encode_plain (tx := tx) no]
    refine .stripped tx ?_ (by region) (by region) ?_
    · simp only [readMemory]
    · simp only [readMemory, BitVec.add_assoc, addLiterals]
      exact at_
  rotate_left
  · refine .full tx ?_ (by region) (by region) ?_
    · simp only [readMemory]
    · simp only [readMemory, BitVec.add_assoc, addLiterals]
      exact at_
  all_goals
    go_call msg.doubleHash _ _ _ [(r 2 + 18446744073709551600#64, 16)]
      (Serialize.Codec.encode tx) with u heap hash
    change Symbolic.Bytes _ _ tx.wtxid.bytes at hash
  · go_run 142
    go_copy heap
    replace hash := hash.copy length.le copy
    go_run 224
    go_copy heap
    replace hash := hash.copy length.le copy
    go_run
    go_return
    exact hash
  · go_run 332
    go_copy heap
    replace hash := hash.copy length.le copy
    go_run 414
    go_copy heap
    replace hash := hash.copy length.le copy
    go_run
    go_return
    exact hash

end BtcLean.Impl.ISA.RV64.Chain
