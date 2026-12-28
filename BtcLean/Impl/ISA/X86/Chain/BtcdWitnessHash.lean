import BtcLean.Impl.ISA.BlockImages.BtcdMerkleAMD64
import BtcLean.Impl.ISA.BlockRules.Encoding
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.TxAt
import BtcLean.Impl.ISA.X86.Chain.Go.HashWords
import BtcLean.Impl.ISA.X86.Chain.Go.Indexed
import BtcLean.Impl.ISA.X86.Chain.Go.MessageLibrary
import BtcLean.Impl.ISA.X86.Chain.TxState

/-!
  # The id with witnesses in btcd on x86-64

  The method WitnessHash of wire.MsgTx looks for an input with a witness. If there
  is one, it hashes the whole serialization. Otherwise it hashes the message for the
  id, which is the same string.

  Checked claims:
  * `leads_wireWitnessHash`: the result is the id with witnesses.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given InputAt TxAt Pointers count_lt count_ne_zero)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {tx : Tx} {f : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The loop that looks for an input with a witness. -/
theorem leads_wireWitness {post : State → Prop} {d : Word}
    (code : Linked G.p BtcdMerkleAMD64.image m) (still : Still S.I S.start m) {n : Nat}
    (small : n < 2 ^ 63) (xs : List SegwitInput) {i : Nat} (count : i + xs.length = n)
    (len : r 2 = BitVec.ofNat 64 n) (index : r 3 = BitVec.ofNat 64 i) (base : r 1 = d)
    (rows : Pointers G.base S (InputAt G.base S) (d + BitVec.ofNat 64 i <<< 3) xs)
    (none : (xs.any fun s => !s.witness.val.isEmpty) = false →
      ∀ q g, Keeps [0, 4, 5, 14, 46, 47, 48] q r →
        Leads G.p G.lib ⟨0x76d5d4#64, q, g, m, fs⟩ post)
    (some : (xs.any fun s => !s.witness.val.isEmpty) = true →
      ∀ q g, Keeps [0, 4, 5, 14, 46, 47, 48] q r →
        Leads G.p G.lib ⟨0x76d582#64, q, g, m, fs⟩ post) :
    Leads G.p G.lib ⟨0x76d570#64, r, f, m, fs⟩ post := by
  induction xs generalizing r f i with
  | nil =>
    obtain rfl : i = n := by simpa using count
    xgo_run
    rw [ite_eq_left le_rfl]
    exact none rfl _ _ (by x_keeps)
  | cons x xs ih =>
    obtain ⟨shown, own, one, rest⟩ := rows_cons rows
    have items := one.witness.len
    have short := one.witness.small
    have shown' : Shown (reads G.p) 8 _ := one.shown
    have own' := one.own
    simp only [BitVec.add_assoc, addLiterals] at items
    rw [List.length_cons] at count
    xgo_run
    rw [ite_eq_right (not_le.mpr ((count_lt (by omega) (by omega)).mpr (by omega)))]
    xgo_run
    rcases Nat.eq_zero_or_pos x.witness.val.length with zero | pos
    · rw [zero, ite_eq_left rfl]
      have empty : x.witness.val.isEmpty = true := by simpa using List.length_eq_zero_iff.mp zero
      simp only [List.any_cons, empty, Bool.not_true, Bool.false_or] at none some
      xgo_run 48
      exact ih (i := i + 1) (by omega) (by xtx_fact) (by xtx_fact) (by xtx_fact) (rows_next rest)
        (fun h q g kept => none h q g (by x_keeps)) (fun h q g kept => some h q g (by x_keeps))
    · have full : x.witness.val.isEmpty = false := by
        simpa using List.length_pos_iff.mp pos
      rw [ite_eq_right (count_ne_zero (by omega) (by omega))]
      exact some (by simp [full]) _ _ (by x_keeps)

set_option maxRecDepth 65536 in
/-- The method WitnessHash of a transaction. The result lies on the stack. -/
theorem leads_wireWitnessHash (msg : MessageLibrary G)
    (code : Linked G.p BtcdMerkleAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 32)] [] (G.deep + 104) G.fee)
    (slot : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 32)) (at_ : TxAt G.base S (r 0) tx) :
    Leads G.p G.lib ⟨btcdAMD64WireWitnessHashBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64WireWitnessHashBase, r, f, m, fs⟩ [(r 4 + 8#64, 32)] G.fee fun _ heap =>
        Symbolic.Bytes heap (r 4 + 8#64) tx.wtxid.bytes) := by
  have shown : Shown (reads G.p) 8 _ := at_.shown
  have own := at_.own
  have len := at_.ins.len
  have lt := at_.ins.small
  have length : tx.wtxid.bytes.length = 32 := tx.wtxid.length_val
  simp only [BitVec.add_assoc, addLiterals] at len
  xgo_start 96
  xgo_run 48
  refine leads_wireWitness code (now.stores (by region)).world.still lt (slots tx) (i := 0)
    (by omega) (by xtx_fact) (by xtx_fact) (by xtx_fact) (rows_first at_.inputs)
    (fun no w g kept => ?_) fun yes w g kept => ?_
  all_goals
    have w0 := (kept 0 (by simp)).trans (by xtx_fact : _ = r 0)
    have w4 := (kept 4 (by simp)).trans (by xtx_fact : _ = r 4 + 18446744073709551520#64)
    have w5 := (kept 5 (by simp)).trans (by xtx_fact : _ = r 4 + 18446744073709551608#64)
    have w14 := (kept 14 (by simp)).trans (by xtx_fact : _ = G.thread)
    have w46 := (kept 46 (by simp)).trans (by xtx_fact : _ = 0#64)
    have w47 := (kept 47 (by simp)).trans (by xtx_fact : _ = 0#64)
    have w48 : Forward w := by
      unfold Forward at forward ⊢
      rw [kept 48 (by simp)]
      simpa only [↓readPut] using forward
    xgo_run
    refine leads_have (fun heap => Message G S heap [(r 4 + 18446744073709551592#64, 16)]
      (r 4 + 18446744073709551592#64) (Serialize.Codec.encode tx)) ?_ fun value => ?_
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
    xgo_call msg.doubleHash _ _ _ _ _ [(r 4 + 18446744073709551592#64, 16)]
      (Serialize.Codec.encode tx) with u heap hash
    change Symbolic.Bytes _ _ tx.wtxid.bytes at hash
    xgo_run
    refine leads_have (fun heap => Symbolic.Bytes heap (r 4 + 8#64) tx.wtxid.bytes)
      (by xgo_hash hash with length) fun hash => ?_
    xgo_return
    exact hash

end BtcLean.Impl.ISA.X86.Chain
