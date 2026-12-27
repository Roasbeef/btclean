import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockHash
import BtcLean.Impl.ISA.RV64.Chain.HoldMemory
import BtcLean.Impl.ISA.RV64.Chain.HoldWork

/-!
  # The hash of a block in a function that owns the best chain

  Checked claims:
  * `HoldRun.hashKnown`: the method `Hash` returns a stored pointer.
  * `HoldRun.hashNew`: it returns a new object with the hash.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n : List (Word × Nat)} {s : BestStore} {t : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e : Nat} {q : Nat → Word} {m : Memory}
  {post : State → Prop} {h : BlockHeader}

/-- A callee can start that uses only ranges of the function. -/
theorem HoldState.plain {rs : List (Word × Nat)} {d k : Nat}
    (run : HoldState G V S H f n s t l W depth e q m) (link : (q 1).toNat % 2 = 0)
    (sub : Covered rs f) (deep : d ≤ depth) (cheap : k ≤ e) (separate : Separate rs []) :
    Ready G S q m rs [] d k := by
  have wide : Covered rs (holdRanges H.i H.v f) := fun r mem => by
    obtain ⟨u, one, part⟩ := sub r mem
    exact ⟨u, .tail _ (.tail _ (.tail _ one)), part⟩
  have both : Covered rs (holdRanges H.i H.v f ++ H.kept) := fun r mem => by
    obtain ⟨u, one, part⟩ := wide r mem
    exact ⟨u, List.mem_append_left _ one, part⟩
  have ready := run.now.ready_pool (run.pool.sub (ks := []) fun _ mem => nomatch mem) .refl link
    run.top run.thread wide both (qs := []) (fun _ mem => nomatch mem) deep cheap separate
  exact ready

/-- The structure at X10 has a pointer to the hash. -/
theorem HoldRun.hashKnown (run : HoldRun G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (code : Linked G.p BtcdProcessRV64.image m)
    (sub : Covered [(q 2 + 8#64, 8), (q 10 + 56#64, 8)] f)
    (separate : Separate [(q 2 + 8#64, 8), (q 10 + 56#64, 8)] []) (deep : G.deep + 648 ≤ depth)
    (cell : Owned G.p.readable G.p.writable 8 (q 10 + 56#64, 8))
    (some : readLE m (q 10 + 56#64) 8 ≠ 0#64) (link : (q 1).toNat % 2 = 0)
    (next : ∀ q' heap, q' 10 = readLE m (q 10 + 56#64) 8 ∧
        readLE heap (q 10 + 56#64) 8 = readLE m (q 10 + 56#64) 8 →
      HoldRun G V C S H f n s t l W c depth e q' heap →
      Spares f [(q 2 + 8#64, 8), (q 10 + 56#64, 8)] m heap → Frozen G.p m heap →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64BlockHashBase, q, m⟩ post :=
  run.work lib coins (leads_blockHashKnown code (run.toHoldState.plain link sub deep (Nat.zero_le _)
    separate) cell some) sub (Nat.zero_le _) next

/-- The structure at X10 has no hash. The function owns the new object. -/
theorem HoldRun.hashNew (run : HoldRun G V C S H f n s t l W c depth e q m) (rt : Runtime G)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (hashes : HashLibrary G)
    (type : Constant S btcdRV64HashTypeBase btcdRV64HashType)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdProcessRV64.image m)
    (sub : Covered [(q 2 + 8#64, 8), (q 10 + 56#64, 8)] f)
    (separate : Separate [(q 2 + 8#64, 8), (q 10 + 56#64, 8)] []) (deep : G.deep + 648 ≤ depth)
    (spill : Owned G.p.readable G.p.writable 8 (q 2 + 8#64, 8))
    (cell : Owned G.p.readable G.p.writable 8 (q 10 + 56#64, 8)) (own : Within S.I (q 10, 8))
    (shown : Shown G.p.readable 8 (q 10, 8)) (head : HeaderAt G S (S.data (q 10)) h)
    (first : Shown G.p.readable 1 (S.data (q 10), 1)) (none : readLE m (q 10 + 56#64) 8 = 0#64)
    (link : (q 1).toNat % 2 = 0) (cheap : 2 * G.fee ≤ e)
    (next : HoldNew G V C S H [(q 2 + 8#64, 8), (q 10 + 56#64, 8)] f n s t l W c depth
      (e - 2 * G.fee) m (q 1) 32 (fun q' heap => Owned G.p.readable G.p.writable 1 (q' 10, 32) ∧
        readLE heap (q 10 + 56#64) 8 = q' 10 ∧ Symbolic.Bytes heap (q' 10) h.hash.bytes) post) :
    Leads G.p G.lib ⟨btcdRV64BlockHashBase, q, m⟩ post :=
  run.grow lib coins (leads_blockHashNew rt hashes type jumps code (run.toHoldState.plain link sub
    deep cheap separate) spill cell own shown head first none) sub cheap next

end BtcLean.Impl.ISA.RV64.Chain
