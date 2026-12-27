import BtcLean.Impl.ISA.X86.Chain.BtcdTxHashFlag
import BtcLean.Impl.ISA.X86.Chain.Go.IdResult
import BtcLean.Impl.ISA.X86.Chain.Go.Narrow

/-!
  # The cached id of a transaction in btcd on x86-64

  Tx.Hash returns the cached id if there is one. Otherwise it computes the id from
  the stored bytes or from the transaction and stores it.

  Checked claims:
  * `leads_txHash`: the result points to the id, and the caches are still right.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given BoxAt Caches Cached covered_front separate_of flag_word
  flagBytes)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {tx : Tx}
  {hs : List (Word × Nat)} {f : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- With a cached id the function changes nothing. -/
theorem leads_txHash_old (code : Linked G.p BtcdMerkleAMD64.image m)
    (ready : Ready G S r m [] [(r 0 + 8#64, 8)] (G.deep + 248) 0)
    (shown : Shown (reads G.p) 8 (r 0 + 8#64, 24)) (some : readLE m (r 0 + 8#64) 8 ≠ 0#64) :
    Leads G.p G.lib ⟨btcdAMD64TxHashBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64TxHashBase, r, f, m, fs⟩ [] 0 fun q _ =>
        q 0 = readLE m (r 0 + 8#64) 8) := by
  xgo_start 240
  xgo_run
  rw [ite_eq_right some]
  xgo_run
  xgo_return

/-- Tx.Hash returns the id. -/
theorem leads_txHash (rt : Runtime G) (msg : MessageLibrary G) (types : BtcdTypes S)
    (types' : MerkleTypes S)
    (code : Linked G.p BtcdMerkleAMD64.image m)
    (sizes : Linked G.p BtcdSizesAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 8), (r 0 + 8#64, 24)] hs
      (G.deep + 248) (4 * G.fee + 2 * tx.strippedSize))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8))
    (far : Apart (r 4 + 8#64, 8) (r 0, 64)) (box : BoxAt G.base S (r 0) tx)
    (caches : Caches G.base m hs (r 0) tx) (small : tx.strippedSize < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdAMD64TxHashBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64TxHashBase, r, f, m, fs⟩ [(r 4 + 8#64, 8), (r 0 + 8#64, 24)]
        (4 * G.fee + 2 * tx.strippedSize) fun q heap =>
          ∃ new, IdResult G m hs (r 0) tx tx.txid new q heap) := by
  have length : tx.txid.bytes.length = 32 := tx.txid.length_val
  have cells : Owned (reads G.p) (writes G.p) 8 (r 0 + 8#64, 24) := box.cells
  have cell : Owned (reads G.p) (writes G.p) 8 (r 0 + 8#64, 8) := by region
  have three : Apart (r 4 + 8#64, 8) (r 0 + 8#64, 24) := by region
  rcases caches.id with none | ⟨some, mem, shown, value⟩
  swap
  · refine (leads_txHash_old code (ready.less (by region) (covered_front (by region)) trivial le_rfl
      (Nat.zero_le _)) box.cells.toShown some).mono fun t back => back.widen ready (by region)
        (Nat.zero_le _) fun q heap same spares kept => ⟨[], ?_⟩
    rw [length] at mem shown
    have old := value.same (heap := heap) length (kept _ mem)
    rw [← same] at mem shown old
    refine ⟨(fun _ mem => nomatch mem), ⟨?_, ?_, ?_⟩, by rwa [List.append_nil], shown, old⟩
    · exact caches.id.same (by simp only [readMemory]) (by simp) kept
    · exact caches.wid.same (by simp only [readMemory]) (by simp) kept
    · exact caches.flag.same (by simp only [readMemory]) (by simp) kept
  rcases box.raw with ⟨nil, -⟩ | ⟨cap, raw⟩
  · refine (leads_txHash_plain rt msg code types (ready.less (by region)
      (covered_front (by region)) (separate_of (by region) fun _ _ => away_nil) le_rfl (by omega))
      spill cell box.shown box.own (box.own'.part (by region)) far none nil box.msg).mono
        fun t back => back.widen ready (by region) (by omega)
          fun q heap ⟨new, obj, at_, value⟩ spares kept => ⟨[(q 0, 32)], ?_⟩
    have shown : Shown (reads G.p) 1 (q 0, 32) := ⟨Nat.mod_one _, obj.read⟩
    refine ⟨by simpa using new, ⟨.new at_ (new.ne_zero (by decide)) (by simp [length])
      (length ▸ shown) value, ?_, ?_⟩, by simp, shown, value⟩
    · exact caches.wid.same (by simp only [readMemory]) (by simp) kept
    · exact caches.flag.same (by simp only [readMemory]) (by simp) kept
  rcases caches.flag with unknown | ⟨some, mem, shown, value⟩
  · refine (leads_txHash_unknown rt msg types types' code sizes (ready.less (by region)
      (covered_front (by region)) (separate_of (by region) fun _ _ => away_nil) le_rfl le_rfl) spill
      far box raw none unknown small).mono fun t back => back.widen ready (by region) le_rfl
        fun q heap ⟨c, newer, shown', new, obj, _, at_, value, flag, bit⟩ spares kept =>
          ⟨[(c, 1), (q 0, 32)], ?_⟩
    have shown : Shown (reads G.p) 1 (q 0, 32) := ⟨Nat.mod_one _, obj.read⟩
    refine ⟨?_, ⟨.new at_ (new.ne_zero (by decide)) (by simp [length]) (length ▸ shown) value, ?_,
      .new flag (newer.ne_zero (by decide)) (by simp [flagBytes]) shown' (flag_word.mpr bit)⟩,
      by simp, shown, value⟩
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨newer, new⟩
    · exact caches.wid.same (by simp only [readMemory]) (by simp) kept
  · have one := ready.separate.away _ (.head _) _ mem
    have two := ready.separate.away _ (.tail _ (.head _)) _ mem
    change (_, 1) ∈ hs at mem
    change Shown _ 1 (_, 1) at shown
    change Apart _ (_, 1) at one two
    generalize at_f : readLE m (r 0 + 24#64) 8 = c at some mem shown value one two
    refine (leads_txHash_known rt msg types types' code sizes (ready.less (by region) ?_
      (by go_separate) le_rfl (by omega)) spill far box raw none at_f some shown
      (flag_word.mp value) small).mono fun t back => back.widen ready (by region) (by omega)
        fun q heap ⟨new, obj, _, at_, value, flag, bit⟩ spares kept => ⟨[(q 0, 32)], ?_⟩
    · simp only [Covered, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true]
      exact ⟨⟨_, .tail _ (.head _), by region⟩, _, List.mem_append_right _ mem, .refl⟩
    have shown : Shown (reads G.p) 1 (q 0, 32) := ⟨Nat.mod_one _, obj.read⟩
    refine ⟨by simpa using new, ⟨.new at_ (new.ne_zero (by decide)) (by simp [length])
      (length ▸ shown) value, ?_, ?_⟩, by simp, shown, value⟩
    · exact caches.wid.same (by simp only [readMemory]) (by simp) kept
    · exact caches.flag.same (by simp only [readMemory]) (by simp) kept

end BtcLean.Impl.ISA.X86.Chain
