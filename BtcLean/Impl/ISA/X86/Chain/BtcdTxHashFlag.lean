import BtcLean.Impl.ISA.X86.Chain.BtcdTxHashCut
import BtcLean.Impl.ISA.X86.Chain.Go.Indexed

/-!
  # The stored bytes of a transaction in btcd on x86-64

  If the structure btcutil.Tx has the serialization, Tx.Hash needs to know whether
  it has witnesses. The answer is cached, too.

  Checked claims:
  * `leads_hashWitness`: the loop finds out whether an input has a witness.
  * `leads_txHash_stored`: the function takes one of its two paths.
  * `leads_txHash_known`, `leads_txHash_unknown`: the function stores the id if it
    has the bytes. In the second case it also stores the answer.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given InputAt TxAt BoxAt RawAt Fresh Now Pointers count_lt
  count_ne_zero)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r u : Nat → Word} {m start : Memory} {tx : Tx}
  {writes_ new : List (Word × Nat)} {cost k : Nat} {b o c pc fs : Word} {f g : Flags}
  {out : (Nat → Word) → Memory → Prop}

set_option maxRecDepth 65536 in
/-- The loop that looks for an input with a witness. The register DL has the answer. -/
theorem leads_hashWitness {post : State → Prop} {d : Word}
    (code : Linked G.p BtcdMerkleAMD64.image m) (still : Still S.I S.start m) {n : Nat}
    (small : n < 2 ^ 63) (xs : List SegwitInput) {i : Nat} (count : i + xs.length = n)
    (len : r 2 = BitVec.ofNat 64 n) (index : r 6 = BitVec.ofNat 64 i) (base : r 3 = d)
    (rows : Pointers G.base S (InputAt G.base S) (d + BitVec.ofNat 64 i <<< 3) xs)
    (next : ∀ q g, (q 2).setWidth 8 =
        (if (xs.any fun s => !s.witness.val.isEmpty) then 1#8 else 0#8) →
      Keeps [0, 1, 4, 5, 14, 46, 47, 48] q r → Leads G.p G.lib ⟨0x77dbcd#64, q, g, m, fs⟩ post) :
    Leads G.p G.lib ⟨0x77dbb7#64, r, f, m, fs⟩ post := by
  induction xs generalizing r f i with
  | nil =>
    obtain rfl : i = n := by simpa using count
    xgo_run
    rw [ite_eq_left le_rfl]
    xgo_run 1037
    refine next _ _ ?_ (by x_keeps)
    simp only [↓readPut, List.any_nil, Bool.false_eq_true, ite_false, lt_irrefl, blend_read_8]
  | cons x xs ih =>
    obtain ⟨shown, own, one, rest⟩ := rows_cons rows
    have items := one.witness.len
    have short := one.witness.small
    have shown' : Shown (reads G.p) 8 _ := one.shown
    have own' := one.own
    simp only [BitVec.add_assoc, addLiterals] at items
    rw [List.length_cons] at count
    have lt : (BitVec.ofNat 64 i).toInt < (BitVec.ofNat 64 n).toInt :=
      (count_lt (by omega) (by omega)).mpr (by omega)
    xgo_run
    rw [ite_eq_right (not_le.mpr lt)]
    xgo_run
    rcases Nat.eq_zero_or_pos x.witness.val.length with zero | pos
    · rw [zero, ite_eq_left rfl]
      have empty : x.witness.val.isEmpty = true := by simpa using List.length_eq_zero_iff.mp zero
      simp only [List.any_cons, empty, Bool.not_true, Bool.false_or] at next
      xgo_run 1015
      exact ih (i := i + 1) (by omega) (by xtx_fact) (by xtx_fact) (by xtx_fact)
        (rows_next rest) fun q g answer kept => next q g answer (by x_keeps)
    · have full : x.witness.val.isEmpty = false := by
        simpa using List.length_pos_iff.mp pos
      rw [ite_eq_right (count_ne_zero (by omega) (by omega))]
      xgo_run 1037
      refine next _ _ ?_ (by x_keeps)
      simp only [↓readPut, List.any_cons, full, Bool.not_false, Bool.true_or, ite_true, lt,
        blend_read_8]

set_option maxRecDepth 65536 in
/-- With the answer the function takes one of its two paths. -/
theorem leads_txHash_stored (rt : Runtime G) (msg : MessageLibrary G) (types : MerkleTypes S)
    (sizes : Linked G.p BtcdSizesAMD64.image m)
    (st : HashState G S u start writes_ new cost k b o c tx r m) (room : HashRoom G u start b o c)
    (box : BoxAt G.base S b tx) {cap : Nat}
    (raw : RawAt G.base S (b + 40#64) (Serialize.Codec.encode tx) cap) (at1 : r 1 = b)
    (answer : (r 2).setWidth 8 = if carries tx then 1#8 else 0#8)
    (enough : 2 * G.fee + 2 * tx.strippedSize ≤ k) (small : tx.strippedSize < 2 ^ 31)
    (result : ∀ q heap, (∀ s ∈ new, Fresh G.base start heap [] s) →
      Stored b o c tx tx.txid q heap → out q heap) :
    Leads G.p G.lib ⟨0x77d91f#64, r, f, m, fs⟩
      (Returned G ⟨pc, u, g, start, fs⟩ writes_ cost out) := by
  obtain ⟨now, code, mid, self, place, flag, bit⟩ := st
  cases some : carries tx with
  | true =>
    rw [some, ite_eq_left rfl] at answer
    xgo_run
    rw [ite_eq_right (by rw [answer]; decide)]
    exact leads_txHash_cut rt msg types sizes ⟨now, code, mid, self, place, flag, bit⟩ room box raw
      at1 enough some small result
  | false =>
    rw [some, ite_eq_right (by decide)] at answer
    xgo_run
    rw [ite_eq_left answer]
    exact leads_txHash_whole rt msg ⟨now, code, mid, self, place, flag, bit⟩ room box raw at1
      (by omega) some (by omega) result

/-- The function has stored a new hash. The flag at `c` is right. -/
def NewId (G : Program) (m : Memory) (b : Word) (tx : Tx) (c : Word) (q : Nat → Word)
    (heap : Memory) : Prop :=
  Fresh G.base m heap [] (q 0, 32) ∧ Owned (reads G.p) (writes G.p) 8 (q 0, 32) ∧
    Stored b (q 0) c tx tx.txid q heap

set_option maxRecDepth 65536 in
/-- Tx.Hash with the stored bytes and a cached answer. -/
theorem leads_txHash_known (rt : Runtime G) (msg : MessageLibrary G) (types : BtcdTypes S)
    (types' : MerkleTypes S) (code : Linked G.p BtcdMerkleAMD64.image m)
    (sizes : Linked G.p BtcdSizesAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 8), (r 0 + 8#64, 8)] [(r 0 + 24#64, 8), (c, 1)]
      (G.deep + 248) (3 * G.fee + 2 * tx.strippedSize))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8))
    (far : Apart (r 4 + 8#64, 8) (r 0, 64)) (box : BoxAt G.base S (r 0) tx) {cap : Nat}
    (raw : RawAt G.base S (r 0 + 40#64) (Serialize.Codec.encode tx) cap)
    (none : readLE m (r 0 + 8#64) 8 = 0#64)
    (flag : readLE m (r 0 + 24#64) 8 = c) (some : c ≠ 0#64) (shown' : Shown (reads G.p) 1 (c, 1))
    (bit : readLE m c 1 = if carries tx then 1#64 else 0#64) (small : tx.strippedSize < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdAMD64TxHashBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64TxHashBase, r, f, m, fs⟩ [(r 4 + 8#64, 8), (r 0 + 8#64, 8)]
        (3 * G.fee + 2 * tx.strippedSize) (NewId G m (r 0) tx c)) := by
  have own : Within S.I (0xa17480#64, 48) := types.hash.own
  have size : readLE S.start 0xa17480#64 8 = 32#64 := types.hash.read 0 8 32 (by decide)
  have shown : Shown (reads G.p) 8 (r 0, 64) := box.shown
  have cells : Owned (reads G.p) (writes G.p) 8 (r 0 + 8#64, 24) := box.cells
  have own1 := box.own
  have own2 := box.own'
  have nil := raw.some
  xgo_start 240
  xgo_run
  rw [ite_eq_right nil]
  xgo_run
  xgo_call rt.newObject _ _ _ _ _ 32 8 with q heap ⟨new, obj, _⟩
  xgo_run
  rw [ite_eq_right some]
  xgo_run 351
  refine leads_txHash_stored (S := S) rt msg types' sizes (c := c) (o := q 0)
    (k := 2 * G.fee + 2 * tx.strippedSize) (new := [(q 0, 32)]) ?_ ?_ box raw (by xtx_fact) ?_
    le_rfl small fun v heap made done => ?_
  · hash_state
  · exact ⟨frame, below, by xtx_fact, link, thread, ⟨low_zero, high_zero⟩, spill, obj, by region,
      by region, by region, by region, by region⟩
  · simp only [↓readPut]
    cases carries tx <;> decide
  · refine ⟨?_, ?_, ?_⟩ <;> rw [done.1]
    · exact made _ (.head _)
    · exact obj
    · exact ⟨done.1, done.2⟩

set_option maxRecDepth 65536 in
/-- Tx.Hash with the stored bytes and no cached answer. -/
theorem leads_txHash_unknown (rt : Runtime G) (msg : MessageLibrary G) (types : BtcdTypes S)
    (types' : MerkleTypes S) (code : Linked G.p BtcdMerkleAMD64.image m)
    (sizes : Linked G.p BtcdSizesAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 8), (r 0 + 8#64, 8), (r 0 + 24#64, 8)] []
      (G.deep + 248) (4 * G.fee + 2 * tx.strippedSize))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8))
    (far : Apart (r 4 + 8#64, 8) (r 0, 64)) (box : BoxAt G.base S (r 0) tx) {cap : Nat}
    (raw : RawAt G.base S (r 0 + 40#64) (Serialize.Codec.encode tx) cap)
    (none : readLE m (r 0 + 8#64) 8 = 0#64)
    (flag : readLE m (r 0 + 24#64) 8 = 0#64) (small : tx.strippedSize < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdAMD64TxHashBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64TxHashBase, r, f, m, fs⟩
        [(r 4 + 8#64, 8), (r 0 + 8#64, 8), (r 0 + 24#64, 8)]
        (4 * G.fee + 2 * tx.strippedSize) fun q heap => ∃ c, Fresh G.base m heap [] (c, 1) ∧
          Shown (reads G.p) 1 (c, 1) ∧ NewId G m (r 0) tx c q heap) := by
  have own : Within S.I (0xa17480#64, 48) := types.hash.own
  have size : readLE S.start 0xa17480#64 8 = 32#64 := types.hash.read 0 8 32 (by decide)
  have ownB : Within S.I (0x9d5840#64, 48) := types'.bool.own
  have sizeB : readLE S.start 0x9d5840#64 8 = 1#64 := types'.bool.read 0 8 1 (by decide)
  have barrier := rt.flag
  have shown : Shown (reads G.p) 8 (r 0, 64) := box.shown
  have cells : Owned (reads G.p) (writes G.p) 8 (r 0 + 8#64, 24) := box.cells
  have own1 := box.own
  have own2 := box.own'
  have nil := raw.some
  have at_ := box.msg
  have shown2 : Shown (reads G.p) 8 _ := at_.shown
  have own3 := at_.own
  have len := at_.ins.len
  have lt := at_.ins.small
  simp only [BitVec.add_assoc, addLiterals] at len
  xgo_start 240
  xgo_run
  rw [ite_eq_right nil]
  xgo_run
  xgo_call rt.newObject _ _ _ _ _ 32 8 with q heap ⟨new, obj, _⟩
  xgo_run
  xgo_call rt.newObject _ _ _ _ _ 1 1 with v heap ⟨new', obj', _⟩
  xgo_run 1015
  refine leads_hashWitness code still lt (slots tx) (i := 0) (by omega) (by xtx_fact)
    (by xtx_fact) (by xtx_fact) (rows_first at_.inputs) fun w g answer kept => ?_
  have w0 := (kept 0 (by simp)).trans (by xtx_fact : _ = v 0)
  have w1 := (kept 1 (by simp)).trans (by xtx_fact : _ = r 0)
  have w4 := (kept 4 (by simp)).trans (by xtx_fact : _ = r 4 + 18446744073709551376#64)
  have w5 := (kept 5 (by simp)).trans (by xtx_fact : _ = r 4 + 18446744073709551608#64)
  have w14 := (kept 14 (by simp)).trans (by xtx_fact : _ = G.thread)
  have w46 := (kept 46 (by simp)).trans (by xtx_fact : _ = 0#64)
  have w47 := (kept 47 (by simp)).trans (by xtx_fact : _ = 0#64)
  xgo_run
  xgo_meet 0x77dbec [1 ↦ r 0, 2, 0 ↦ v 0] with u heap
  xgo_run 351
  change (w 2).setWidth 8 = if carries tx then 1#8 else 0#8 at answer
  refine leads_txHash_stored (S := S) rt msg types' sizes (c := v 0) (o := q 0)
    (k := 2 * G.fee + 2 * tx.strippedSize) (new := [(v 0, 1), (q 0, 32)]) ?_ ?_ box raw
    (by xtx_fact) ?_ le_rfl small fun v heap made done => ?_
  · refine ⟨by go_state, code, by xgo_midway, by xtx_fact, by xtx_fact, by xtx_fact, ?_⟩
    simp only [readMemory, answer]
    cases carries tx <;> decide
  · exact ⟨frame, below, by xtx_fact, link, thread, ⟨low_zero, high_zero⟩, spill, obj, by region,
      by region, by region, by region, by region⟩
  · simp only [↓readPut]
    exact answer
  · refine ⟨_, made _ (.head _), obj'.toShown, ?_, ?_, ?_⟩
    · rw [done.1]
      exact made _ (.tail _ (.head _))
    · rw [done.1]
      exact obj
    · rw [done.1]
      exact ⟨done.1, done.2⟩

end BtcLean.Impl.ISA.X86.Chain
