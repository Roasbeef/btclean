import BtcLean.Impl.ISA.BlockImages.BtcdIndexRV64
import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdLock
import BtcLean.Impl.ISA.RV64.Chain.Go.IndexAt
import BtcLean.Impl.ISA.RV64.Chain.Go.IndexCall
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolMeet

/-!
  # Adding a node to btcd's block index

  Checked claims:
  * `leads_indexAdd`: `AddNode` stores the node under its hash. It notes that the
    database does not have the node yet. The other nodes stay.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {r : Nat → Word} {m : Memory}
  {f : List (BitVec 8) → Word} {n : Nat} {p d : Word} {ms hs : List (Word × Nat)} {K : Finset Word}
  {k : List (BitVec 8)}

set_option maxRecDepth 65536 in
/-- `AddNode` adds the node at X11 to the map at `p` and to the set of new nodes
at `d`. Both may get new ranges. -/
theorem leads_indexAdd (rt : Runtime G) (lib : IndexLibrary G V)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (locks : Linked G.p BtcdLockRV64.image m)
    (code : Linked G.p BtcdIndexRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 16), (r 10 + 24#64, 24)]
      ([(r 11 + 16#64, 32), (r 10 + 48#64, 8), (r 10 + 56#64, 8)] ++ (ms ++ hs)) (G.deep + 48 + 40)
      (V.total n + V.total K.card))
    (able : ∀ s ∈ ms ++ hs, Able G S s)
    (apart : ∀ s ∈ ms ++ hs, Away s [(r 11 + 16#64, 32), (r 10 + 48#64, 8), (r 10 + 56#64, 8)])
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16))
    (obj : Shown G.p.readable 8 (r 10, 64))
    (lock : Owned G.p.readable G.p.writable 8 (r 10 + 24#64, 24))
    (free : LockAt m (r 10 + 24#64) 0#64 0#64 0#64)
    (map : readLE m (r 10 + 48#64) 8 = p) (set : readLE m (r 10 + 56#64) 8 = d)
    (nodes : V.nodes m p ms f n) (marks : V.marks m d hs K)
    (shown : Shown G.p.readable 1 (r 11, 48)) (key : keyAt m (r 11 + 16#64) 32 = k)
    (far : ∀ s ∈ ms, Away s hs) :
    Leads G.p G.lib ⟨btcdRV64IndexAddBase, r, m⟩
      (Returned G ⟨btcdRV64IndexAddBase, r, m⟩
        ([(r 2 + 8#64, 16), (r 10 + 24#64, 24)] ++ (ms ++ hs)) (V.total n + V.total K.card)
        fun _ heap => LockAt heap (r 10 + 24#64) 0#64 0#64 0#64 ∧ ∃ ms' hs',
          V.nodes heap p ms' (Function.update f k (r 11)) (n + 1) ∧
          V.marks heap d hs' (insert (r 11) K) ∧ (∀ s ∈ ms', Away s hs') ∧
          (∀ s ∈ ms', Fresh G m heap ms s) ∧ ∀ s ∈ hs', Fresh G m heap hs s) := by
  have pool := ready.pool able apart (n := 40) (by omega) rfl
  have ready' := ready.known
  clear ready able apart
  go_start 40
  replace now := now.widen (hs := ms ++ hs)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  go_run
  go_keep pool leads_writeLock locks with q heap taken
  · exact free.same (by region)
  obtain ⟨own, own'⟩ := pool.split
  replace nodes := lib.nodes_same nodes fun s mem => bytes s (List.mem_append_left _ mem)
  replace marks := lib.marks_same marks fun s mem => bytes s (List.mem_append_right _ mem)
  replace key : keyAt heap (r 11 + 16#64) 32 = k := (key_same (by region)).trans key
  clear bytes pool
  go_run
  refine leads_assign lib now own own' far (f := f) (n := n) (b := k) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_
  case refine_1 =>
    refine lib.nodes_same nodes (own.same (w := [(r 2 + 18446744073709551576#64, 40)]) ?_ ?_) <;>
      go_side
  case refine_14 => simpa only [↓readPut, readKnown] using key
  case refine_16 =>
    clear nodes own own'
    go_next q heap ⟨own', bytes, rest, ⟨own, near, freshes⟩, apart, slot, nodes⟩
    replace marks := lib.marks_same marks bytes
    clear bytes
    have barrier := rt.flag
    have pools := (own.split (hs := [(q 10, 8)])).2.join own'
    replace pools := pools.more (qs := [(q 10, 8)]) fun s mem t one => by
      obtain rfl := List.mem_singleton.mp one
      rcases List.mem_append.mp mem with mem | mem
      · exact (apart s mem).symm
      · exact (near _ (.head _) s mem).symm
    replace now := now.take own
    have place := own.away _ (.head _)
    clear own own'
    simp only [List.cons_append, List.nil_append] at now pools
    go_run
    go_meet_keep pools 0x2dd62c [10, 12 ↦ r 11] with u heap
    obtain ⟨own, own'⟩ := pools.split
    replace marks := lib.marks_same marks fun s mem => bytes s (List.mem_append_right _ mem)
    replace nodes := fun heap' v (same : ∀ s ∈ rest, Same s heap heap') at_ =>
      nodes heap' v (fun s mem x hit =>
        (same s mem x hit).trans (bytes s (List.mem_append_left _ mem) x hit)) at_
    clear bytes pools
    go_run
    refine leads_mark lib now own' own (fun s mem t one => (near t (.tail _ one) s mem).symm)
      (K := K) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    case refine_1 =>
      refine lib.marks_same marks (own'.same (w := [(q 10, 8)]) ?_ ?_) <;> go_side
    case refine_12 =>
      clear marks own own'
      go_next v heap ⟨own, bytes, elem, hs', ⟨own', near', freshes'⟩, marks⟩
      replace nodes := nodes heap (r 11) bytes (by simp only [readMemory])
      clear bytes
      have pools := own.join own'
      clear own own'
      replace taken := taken.same (m' := heap) (by region)
      go_run
      go_keep pools leads_writeUnlock locks with x heap free
      go_run
      go_return
      have old (s : Word × Nat) (mem : s ∈ rest) := bytes s (List.mem_append_left _ mem)
      have new (s : Word × Nat) (mem : s ∈ hs') := bytes s (List.mem_append_right _ mem)
      refine ⟨free, (q 10, 8) :: rest, hs', lib.nodes_same nodes ?_, lib.marks_same marks new,
        ?_, ?_, fun s mem => (freshes' s mem).last (pools.held s (List.mem_append_right _ mem))⟩
      · exact List.forall_mem_cons.mpr ⟨by region, old⟩
      · refine List.forall_mem_cons.mpr ⟨fun t mem => ?_, fun s mem t one => ?_⟩
        · exact (pools.away t (List.mem_append_right _ mem) (q 10, 8) (by simp)).symm
        · exact (near' t one s mem).symm
      · refine List.forall_mem_cons.mpr ⟨?_, fun s mem => ?_⟩
        · exact (freshes _ (.head _)).last (now.held _ (by simp))
        · exact (freshes s (.tail _ mem)).last (pools.held s (List.mem_append_left _ mem))
    all_goals go_side
  all_goals go_side

end BtcLean.Impl.ISA.RV64.Chain
