import BtcLean.Impl.ISA.RV64.Chain.BtcdTxHashCut

/-!
  # The stored bytes of a transaction in btcd on RV64

  If the structure btcutil.Tx has the serialization, Tx.Hash needs to know whether
  it has witnesses. The answer is cached, too.

  Checked claims:
  * `leads_hashWitness`: the loop finds out whether an input has a witness.
  * `leads_txHash_stored`: the function takes one of its two paths.
  * `leads_txHash_known`, `leads_txHash_unknown`: the function stores the id if it
    has the bytes. In the second case it also stores the answer.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r u : Nat → Word} {m start : Memory} {tx : Tx}
  {writes new : List (Word × Nat)} {cost k : Nat} {b o f pc : Word}
  {out : (Nat → Word) → Memory → Prop}

set_option maxRecDepth 65536 in
/-- The loop that looks for an input with a witness. Register 9 has the answer. -/
theorem leads_hashWitness {post : Btcd.RiscV.State → Prop}
    (code : Linked G.p BtcdMerkleRV64.image m) (still : Still S.I S.start m) {n : Nat}
    (small : n < 2 ^ 63) (xs : List SegwitInput) {i : Nat} (count : i + xs.length = n)
    (len : r 6 = BitVec.ofNat 64 n) (index : r 8 = BitVec.ofNat 64 i)
    (rows : Pointers G S (InputAt G S) (r 7) xs)
    (next : ∀ q, q 9 = (if (xs.any fun s => !s.witness.val.isEmpty) then 1#64 else 0#64) →
      Keeps [1, 2, 5, 10, 27] q r → Leads G.p G.lib ⟨0x2bb71c#64, q, m⟩ post) :
    Leads G.p G.lib ⟨0x2bb706#64, r, m⟩ post := by
  induction xs generalizing r i with
  | nil =>
    obtain rfl : i = n := by simpa using count
    go_run
    rw [ite_eq_left le_rfl, ite_eq_right (lt_irrefl _)]
    exact next _ (by simp only [↓readPut, List.any_nil, Bool.false_eq_true, ite_false])
      (by rv_keeps)
  | cons x xs ih =>
    obtain ⟨shown, own, one, rest⟩ := rows
    have items := one.witness.len
    have short := one.witness.small
    have shown' := one.shown
    have own' := one.own
    simp only [BitVec.add_assoc, addLiterals] at items
    rw [List.length_cons] at count
    have lt : (BitVec.ofNat 64 i).toInt < (BitVec.ofNat 64 n).toInt :=
      (count_lt (by omega) (by omega)).mpr (by omega)
    go_run
    rw [ite_eq_right (not_le.mpr lt), ite_eq_left lt]
    go_run
    rcases Nat.eq_zero_or_pos x.witness.val.length with zero | pos
    · rw [zero, ite_eq_left rfl]
      have empty : x.witness.val.isEmpty = true := by simpa using List.length_eq_zero_iff.mp zero
      simp only [List.any_cons, empty, Bool.not_true, Bool.false_or] at next
      go_run 1030
      exact ih (i := i + 1) (by omega) (by go_word) (by go_word)
        (by simpa only [↓readPut, readKnown] using rest)
        fun q answer kept => next q answer (by rv_keeps)
    · have full : x.witness.val.isEmpty = false := by
        simpa using List.length_pos_iff.mp pos
      rw [ite_eq_right (count_ne_zero (by omega) (by omega))]
      exact next _ (by simp only [↓readPut, List.any_cons, full, Bool.not_false, Bool.true_or,
        ite_true]) (by rv_keeps)

set_option maxRecDepth 65536 in
/-- With the answer the function takes one of its two paths. -/
theorem leads_txHash_stored (rt : Runtime G) (msg : MessageLibrary G) (types : MerkleTypes S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdMerkleRV64.image m)
    (sizes : Linked G.p BtcdSizesRV64.image m)
    (now : Now G S ⟨u 2, writes, cost, start⟩ (u 2 + 18446744073709551376#64) G.deep
      (hashRanges (u 2) b o) ((b + 24#64, 8) :: (f, 1) :: hashRanges (u 2) b o) new k m)
    (room : HashRoom G (u 2) b o f) (box : BoxAt G S b tx) {cap : Nat}
    (raw : RawAt G S (b + 40#64) (Serialize.Codec.encode tx) cap)
    (top : r 2 = u 2 + 18446744073709551376#64) (thread : r 27 = G.thread)
    (thread' : u 27 = G.thread) (link : (u 1).toNat % 2 = 0)
    (back : readLE m (u 2 + 18446744073709551376#64) 8 = u 1)
    (self : readLE m (u 2 + 8#64) 8 = b) (at5 : r 5 = b)
    (place : readLE m (u 2 + 18446744073709551600#64) 8 = o)
    (flag : readLE m (b + 24#64) 8 = f)
    (bit : readLE m f 1 = if carries tx then 1#64 else 0#64)
    (answer : r 6 = if carries tx then 1#64 else 0#64)
    (enough : 2 * G.fee + 2 * tx.strippedSize ≤ k) (small : tx.strippedSize < 2 ^ 31)
    (result : ∀ q heap, (∀ s ∈ new, Fresh G start heap [] s) → Stored b o f tx tx.txid q heap →
      out q heap) :
    Leads G.p G.lib ⟨0x2bb4cc#64, r, m⟩ (Returned G ⟨pc, u, start⟩ writes cost out) := by
  cases some : carries tx with
  | true =>
    rw [some, ite_eq_left rfl] at answer
    go_run 468
    exact leads_txHash_cut rt msg types jumps code sizes now room box raw (by tx_fact) (by tx_fact)
      thread' link back self (by tx_fact) place flag bit enough some small result
  | false =>
    rw [some, ite_eq_right (by decide)] at answer
    go_run 856
    exact leads_txHash_whole rt msg jumps code now room box raw (by tx_fact) (by tx_fact)
      thread' link back self (by tx_fact) place flag bit (by omega) some (by omega) result

/-- The function has stored a new hash. The flag at `f` is right. -/
def NewId (G : Program) (m : Memory) (b : Word) (tx : Tx) (f : Word) (q : Nat → Word)
    (heap : Memory) : Prop :=
  Fresh G m heap [] (q 10, 32) ∧ Owned G.p.readable G.p.writable 8 (q 10, 32) ∧
    Stored b (q 10) f tx tx.txid q heap

set_option maxRecDepth 65536 in
/-- Tx.Hash with the stored bytes and a cached answer. -/
theorem leads_txHash_known (rt : Runtime G) (msg : MessageLibrary G) (types : BtcdTypes S)
    (types' : MerkleTypes S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdMerkleRV64.image m)
    (sizes : Linked G.p BtcdSizesRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 8), (r 10 + 8#64, 8)] [(r 10 + 24#64, 8), (f, 1)]
      (G.deep + 240) (3 * G.fee + 2 * tx.strippedSize))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8))
    (far : Apart (r 2 + 8#64, 8) (r 10, 64)) (box : BoxAt G S (r 10) tx) {cap : Nat}
    (raw : RawAt G S (r 10 + 40#64) (Serialize.Codec.encode tx) cap)
    (none : readLE m (r 10 + 8#64) 8 = 0#64)
    (flag : readLE m (r 10 + 24#64) 8 = f) (some : f ≠ 0#64) (shown' : Shown G.p.readable 1 (f, 1))
    (bit : readLE m f 1 = if carries tx then 1#64 else 0#64) (small : tx.strippedSize < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdRV64TxHashBase, r, m⟩
      (Returned G ⟨btcdRV64TxHashBase, r, m⟩ [(r 2 + 8#64, 8), (r 10 + 8#64, 8)]
        (3 * G.fee + 2 * tx.strippedSize) (NewId G m (r 10) tx f)) := by
  have own : Within S.I (0x4f4000#64, 48) := types.hash.own
  have size : readLE S.start 0x4f4000#64 8 = 32#64 := types.hash.read 0 8 32 (by decide)
  have shown := box.shown
  have cells := box.cells
  have own1 := box.own
  have own2 := box.own'
  have nil := raw.some
  go_start 240
  go_run
  rw [ite_eq_right nil]
  go_run
  go_call rt.newObject _ _ _ 32 8 with q heap ⟨new, obj, _⟩
  go_run
  rw [ite_eq_right some]
  go_run 460
  exact leads_txHash_stored rt msg types' jumps code sizes (f := f) (o := q 10)
    (k := 2 * G.fee + 2 * tx.strippedSize) (new := [(q 10, 32)]) (by go_state)
    ⟨frame, spill, obj, by region, by region, by region, by region⟩ box raw (by tx_fact)
    (by tx_fact) (by tx_fact) link (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)
    (by tx_fact) (by tx_fact) (by tx_fact) le_rfl small fun v heap made done => by
      refine ⟨?_, ?_, ?_⟩ <;> rw [done.1]
      · exact made _ (.head _)
      · exact obj
      · exact ⟨done.1, done.2⟩

set_option maxRecDepth 65536 in
/-- Tx.Hash with the stored bytes and no cached answer. -/
theorem leads_txHash_unknown (rt : Runtime G) (msg : MessageLibrary G) (types : BtcdTypes S)
    (types' : MerkleTypes S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdMerkleRV64.image m)
    (sizes : Linked G.p BtcdSizesRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 8), (r 10 + 8#64, 8), (r 10 + 24#64, 8)] []
      (G.deep + 240) (4 * G.fee + 2 * tx.strippedSize))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8))
    (far : Apart (r 2 + 8#64, 8) (r 10, 64)) (box : BoxAt G S (r 10) tx) {cap : Nat}
    (raw : RawAt G S (r 10 + 40#64) (Serialize.Codec.encode tx) cap)
    (none : readLE m (r 10 + 8#64) 8 = 0#64)
    (flag : readLE m (r 10 + 24#64) 8 = 0#64) (small : tx.strippedSize < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdRV64TxHashBase, r, m⟩
      (Returned G ⟨btcdRV64TxHashBase, r, m⟩
        [(r 2 + 8#64, 8), (r 10 + 8#64, 8), (r 10 + 24#64, 8)]
        (4 * G.fee + 2 * tx.strippedSize) fun q heap => ∃ f, Fresh G m heap [] (f, 1) ∧
          Shown G.p.readable 1 (f, 1) ∧ NewId G m (r 10) tx f q heap) := by
  have own : Within S.I (0x4f4000#64, 48) := types.hash.own
  have size : readLE S.start 0x4f4000#64 8 = 32#64 := types.hash.read 0 8 32 (by decide)
  have ownB : Within S.I (0x4b2560#64, 48) := types'.bool.own
  have sizeB : readLE S.start 0x4b2560#64 8 = 1#64 := types'.bool.read 0 8 1 (by decide)
  have barrier := rt.flag
  have shown := box.shown
  have cells := box.cells
  have own1 := box.own
  have own2 := box.own'
  have nil := raw.some
  have at_ := box.msg
  have shown2 := at_.shown
  have own3 := at_.own
  have len := at_.ins.len
  have lt := at_.ins.small
  simp only [BitVec.add_assoc, addLiterals] at len
  go_start 240
  go_run
  rw [ite_eq_right nil]
  go_run
  go_call rt.newObject _ _ _ 32 8 with q heap ⟨new, obj, _⟩
  go_run
  go_call rt.newObject _ _ _ 1 1 with v heap ⟨new', obj', _⟩
  go_run 1030
  refine leads_hashWitness code still lt (slots tx) (i := 0) (by omega) (by tx_fact) (by tx_fact)
    (by simpa only [↓readPut, readKnown] using at_.inputs) fun w answer kept => ?_
  have w2 := (kept 2 (by simp)).trans (by tx_fact : _ = r 2 + 18446744073709551376#64)
  have w5 := (kept 5 (by simp)).trans (by tx_fact : _ = r 10)
  have w10 := (kept 10 (by simp)).trans (by tx_fact : _ = v 10)
  have w27 := (kept 27 (by simp)).trans (by tx_fact : _ = G.thread)
  change w 9 = if carries tx then 1#64 else 0#64 at answer
  go_run
  go_meet 0x2bb73c [5 ↦ r 10, 9 ↦ if carries tx then 1#64 else 0#64, 10 ↦ v 10] with u heap
  go_run 460
  refine leads_txHash_stored rt msg types' jumps code sizes (f := v 10) (o := q 10)
    (k := 2 * G.fee + 2 * tx.strippedSize) (new := [(v 10, 1), (q 10, 32)]) (by go_state)
    ⟨frame, spill, obj, by region, by region, by region, by region⟩ box raw (by tx_fact)
    (by tx_fact) (by tx_fact) link (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)
    (by tx_fact) ?_ (by tx_fact) le_rfl small fun v heap made done => ?_
  · simp only [readMemory]
    cases carries tx <;> rfl
  · refine ⟨_, made _ (.head _), obj'.toShown, ?_, ?_, ?_⟩
    · rw [done.1]
      exact made _ (.tail _ (.head _))
    · rw [done.1]
      exact obj
    · rw [done.1]
      exact ⟨done.1, done.2⟩

end BtcLean.Impl.ISA.RV64.Chain
