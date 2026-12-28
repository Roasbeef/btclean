import BtcLean.Impl.ISA.RV64.Chain.BtcdTxHashCached
import BtcLean.Impl.ISA.RV64.Chain.BtcdWitnessHash

/-!
  # The cached id with witnesses in btcd on RV64

  The method WitnessHash of btcutil.Tx returns the cached id with witnesses if there
  is one. Otherwise it hashes the stored bytes or asks the transaction, and it stores
  the result.

  Checked claims:
  * `leads_txWitnessHash`: the result points to the id with witnesses, and the
    caches are still right.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {tx : Tx}
  {hs : List (Word × Nat)}

set_option maxRecDepth 65536 in
/-- With a cached id the method changes nothing. -/
theorem leads_txWitnessHash_old (code : Linked G.p BtcdMerkleRV64.image m)
    (ready : Ready G S r m [] [(r 10 + 16#64, 8)] (G.deep + 168) 0)
    (shown : Shown G.p.readable 8 (r 10 + 8#64, 24)) (some : readLE m (r 10 + 16#64) 8 ≠ 0#64) :
    Leads G.p G.lib ⟨btcdRV64TxWitnessHashBase, r, m⟩
      (Returned G ⟨btcdRV64TxWitnessHashBase, r, m⟩ [] 0 fun q _ =>
        q 10 = readLE m (r 10 + 16#64) 8) := by
  go_start 72
  go_run
  rw [ite_eq_right some]
  go_run
  go_return

set_option maxRecDepth 65536 in
/-- Without a cached id the method computes it. -/
theorem leads_txWitnessHash_new (rt : Runtime G) (msg : MessageLibrary G) (types : BtcdTypes S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdMerkleRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 8), (r 10 + 16#64, 8)] [] (G.deep + 168) (2 * G.fee))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8))
    (far : Apart (r 2 + 8#64, 8) (r 10, 64)) (box : BoxAt G S (r 10) tx)
    (none : readLE m (r 10 + 16#64) 8 = 0#64)
    (small : (Serialize.Codec.encode tx).length < 2 ^ 32) :
    Leads G.p G.lib ⟨btcdRV64TxWitnessHashBase, r, m⟩
      (Returned G ⟨btcdRV64TxWitnessHashBase, r, m⟩ [(r 2 + 8#64, 8), (r 10 + 16#64, 8)]
        (2 * G.fee) (NewHash G m (r 10 + 16#64) tx.wtxid)) := by
  have own : Within S.I (0x4f4000#64, 48) := types.hash.own
  have size : readLE S.start 0x4f4000#64 8 = 32#64 := types.hash.read 0 8 32 (by decide)
  have length : tx.wtxid.bytes.length = 32 := tx.wtxid.length_val
  have barrier := rt.flag
  obtain ⟨shown, cells, own1, own2, at_, raw⟩ := box
  go_start 72
  go_run
  go_call rt.newObject _ _ _ 32 8 with q heap ⟨new, obj, _⟩
  go_run
  rcases raw with ⟨-, zero⟩ | ⟨cap, text, -, len, space, fit, few⟩
  · rw [zero, ite_eq_left rfl]
    go_run
    go_call leads_wireWitnessHash with u heap hash
    go_run 180
    go_copy heap
    replace hash := hash.copy length.le copy
    go_run
    go_meet 0x2bb90c [5 ↦ r 10, 10 ↦ q 10] with v heap
    go_run
    go_return
    have out : v 10 = q 10 := by with_reducible assumption
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [↓readPut, out] using made _ (by simp)
    · simpa only [↓readPut, out] using obj
    · simp only [↓readPut, readMemory]
    · simpa only [↓readPut, out] using hash.same length (by region)
  · simp only [BitVec.add_assoc, addLiterals] at len space
    have some : BitVec.ofNat 64 (Serialize.Codec.encode tx).length ≠ 0#64 := by
      refine count_ne_zero (by omega) ?_
      have := strippedSize_eq_sum tx
      have := size_eq_sum tx
      omega
    rw [len, ite_eq_right some]
    have shownText := text.shown
    have ownText := text.own
    go_hold ownText
    go_run
    refine leads_have (fun heap => Symbolic.Bytes heap (readLE S.start (r 10 + 40#64) 8)
      (Serialize.Codec.encode tx)) (text.bytes (now.stores (by region)).world.still)
        fun source => ?_
    go_call msg.doubleHashSlice _ _ _ (Serialize.Codec.encode tx) with u heap hash
    change Symbolic.Bytes _ _ tx.wtxid.bytes at hash
    go_run 86
    go_copy heap
    replace hash := hash.copy length.le copy
    go_run
    go_meet 0x2bb90c [5 ↦ r 10, 10 ↦ q 10] with v heap
    go_run
    go_return
    have out : v 10 = q 10 := by with_reducible assumption
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [↓readPut, out] using made _ (by simp)
    · simpa only [↓readPut, out] using obj
    · simp only [↓readPut, readMemory]
    · simpa only [↓readPut, out] using hash.same length (by region)

/-- The method WitnessHash returns the id with witnesses. -/
theorem leads_txWitnessHash (rt : Runtime G) (msg : MessageLibrary G) (types : BtcdTypes S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdMerkleRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 8), (r 10 + 8#64, 24)] hs (G.deep + 168) (2 * G.fee))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8))
    (far : Apart (r 2 + 8#64, 8) (r 10, 64)) (box : BoxAt G S (r 10) tx)
    (caches : Caches G m hs (r 10) tx) (small : (Serialize.Codec.encode tx).length < 2 ^ 32) :
    Leads G.p G.lib ⟨btcdRV64TxWitnessHashBase, r, m⟩
      (Returned G ⟨btcdRV64TxWitnessHashBase, r, m⟩ [(r 2 + 8#64, 8), (r 10 + 8#64, 24)]
        (2 * G.fee) fun q heap => ∃ new, IdResult G m hs (r 10) tx tx.wtxid new q heap) := by
  have length : tx.wtxid.bytes.length = 32 := tx.wtxid.length_val
  have cells := box.cells
  have three : Apart (r 2 + 8#64, 8) (r 10 + 8#64, 24) := by region
  rcases caches.wid with none | ⟨some, mem, shown, value⟩
  · refine (leads_txWitnessHash_new rt msg types jumps code (ready.less (by region)
      (covered_front (by region)) (separate_of (by region) fun _ _ => away_nil) le_rfl le_rfl)
      spill far box none small).mono fun t back => back.widen ready (by region) le_rfl
        fun q heap ⟨new, obj, at_, value⟩ spares kept => ⟨[(q 10, 32)], ?_⟩
    have shown : Shown G.p.readable 1 (q 10, 32) := ⟨Nat.mod_one _, obj.read⟩
    refine ⟨by simpa using new, ⟨?_, .new at_ (new.ne_zero (by decide)) (by simp [length])
      (length ▸ shown) value, ?_⟩, by simp, shown, value⟩
    · exact caches.id.same (by simp only [readMemory]) (by simp) kept
    · exact caches.flag.same (by simp only [readMemory]) (by simp) kept
  · refine (leads_txWitnessHash_old code (ready.less (by region) (covered_front (by region))
      trivial le_rfl (Nat.zero_le _)) box.cells.toShown some).mono fun t back =>
        back.widen ready (by region) (Nat.zero_le _) fun q heap same spares kept => ⟨[], ?_⟩
    rw [length] at mem shown
    have old := value.same (heap := heap) length (kept _ mem)
    rw [← same] at mem shown old
    refine ⟨(fun _ mem => nomatch mem), ⟨?_, ?_, ?_⟩, by rwa [List.append_nil], shown, old⟩
    · exact caches.id.same (by simp only [readMemory]) (by simp) kept
    · exact caches.wid.same (by simp only [readMemory]) (by simp) kept
    · exact caches.flag.same (by simp only [readMemory]) (by simp) kept

end BtcLean.Impl.ISA.RV64.Chain
