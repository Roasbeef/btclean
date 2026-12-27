import BtcLean.Impl.ISA.BlockImages.BtcdIndexAMD64
import BtcLean.Impl.ISA.X86.Chain.BtcdLock
import BtcLean.Impl.ISA.X86.Chain.Go.IndexAt
import BtcLean.Impl.ISA.X86.Chain.Go.IndexCall
import BtcLean.Impl.ISA.X86.Chain.Go.Leaf
import BtcLean.Impl.ISA.X86.Chain.Go.PoolMeet

/-!
  # Adding a node to btcd's block index

  Checked claims:
  * `leads_indexAdd`: `AddNode` stores the node under its hash. It notes that the
    database does not have the node yet. The other nodes stay.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able Fresh Given IndexView keyAt key_same)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {r : Nat → Word} {m : Memory}
  {g : Flags} {fs : Word}
  {f : List (BitVec 8) → Word} {n : Nat} {p d : Word} {ms hs : List (Word × Nat)} {K : Finset Word}
  {k : List (BitVec 8)}

set_option maxRecDepth 65536 in
/-- `AddNode` adds the node at RBX to the map at `p` and to the set of new nodes
at `d`. Both may get new ranges. -/
theorem leads_indexAdd (rt : Runtime G) (lib : IndexLibrary G V)
    (locks : Linked G.p BtcdLockAMD64.image m)
    (code : Linked G.p BtcdIndexAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 16), (r 0 + 24#64, 24)]
      ([(r 3 + 16#64, 32), (r 0 + 48#64, 8), (r 0 + 56#64, 8)] ++ (ms ++ hs)) (G.deep + 56 + 48)
      (V.total n + V.total K.card))
    (able : ∀ s ∈ ms ++ hs, Able G.base S s)
    (apart : ∀ s ∈ ms ++ hs,
      Away s [(r 4, 8), (r 3 + 16#64, 32), (r 0 + 48#64, 8), (r 0 + 56#64, 8)])
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16))
    (obj : Shown (reads G.p) 8 (r 0, 64))
    (lock : Owned (reads G.p) (writes G.p) 8 (r 0 + 24#64, 24))
    (free : LockAt m (r 0 + 24#64) 0#64 0#64 0#64)
    (map : readLE m (r 0 + 48#64) 8 = p) (set : readLE m (r 0 + 56#64) 8 = d)
    (nodes : V.nodes m p ms f n) (marks : V.marks m d hs K)
    (shown : Shown (reads G.p) 1 (r 3, 48)) (key : keyAt m (r 3 + 16#64) 32 = k)
    (far : ∀ s ∈ ms, Away s hs) :
    Leads G.p G.lib ⟨btcdAMD64IndexAddBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64IndexAddBase, r, g, m, fs⟩
        ([(r 4 + 8#64, 16), (r 0 + 24#64, 24)] ++ (ms ++ hs)) (V.total n + V.total K.card)
        fun _ heap => LockAt heap (r 0 + 24#64) 0#64 0#64 0#64 ∧ ∃ ms' hs',
          V.nodes heap p ms' (Function.update f k (r 3)) (n + 1) ∧
          V.marks heap d hs' (insert (r 3) K) ∧ (∀ s ∈ ms', Away s hs') ∧
          (∀ s ∈ ms', Fresh G.base m heap ms s) ∧ ∀ s ∈ hs', Fresh G.base m heap hs s) := by
  have pool := ready.pool able apart (n := 48) (by omega) rfl
  have ready' := ready.known
  clear ready able apart
  xgo_start 40
  replace now := now.widen (hs := ms ++ hs)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  xgo_run
  xgo_keep pool leads_writeLock locks with q heap taken
  · exact free.same (by region)
  obtain ⟨own, own'⟩ := pool.split
  replace nodes := lib.nodes_same nodes fun s mem => bytes s (List.mem_append_left _ mem)
  replace marks := lib.marks_same marks fun s mem => bytes s (List.mem_append_right _ mem)
  replace key : keyAt heap (r 3 + 16#64) 32 = k := (key_same (by region)).trans key
  clear bytes pool
  xgo_run
  refine leads_assign lib now own own' far (f := f) (n := n) (b := k) ?map ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?key ?_ ?onward
  case map =>
    refine lib.nodes_same nodes (own.same (w := [(r 4 + 18446744073709551568#64, 48)]) ?_ ?_) <;>
      xgo_side
  case key =>
    simp only [↓readPut]
    exact (key_same (by region)).trans key
  case onward =>
    clear nodes own own'
    xgo_next q heap ⟨own', bytes, rest, ⟨own, near, freshes⟩, apart, slot, nodes⟩
    replace marks := lib.marks_same marks bytes
    clear bytes
    have barrier := rt.flag
    have pools := (own.split (hs := [(q 0, 8)])).2.join own'
    replace pools := pools.more (qs := [(q 0, 8)]) fun s mem t one => by
      obtain rfl := List.mem_singleton.mp one
      rcases List.mem_append.mp mem with mem | mem
      · exact (apart s mem).symm
      · exact (near _ (.head _) s mem).symm
    replace now := now.take own
    have place := own.away _ (.head _)
    clear own own'
    simp only [List.cons_append, List.nil_append] at now pools
    xgo_run
    xgo_meet_keep pools 0x7a2bb1 [0, 1 ↦ r 3] with u heap
    obtain ⟨own, own'⟩ := pools.split
    replace marks := lib.marks_same marks fun s mem => bytes s (List.mem_append_right _ mem)
    replace nodes := fun heap' v (same : ∀ s ∈ rest, Same s heap heap') at_ =>
      nodes heap' v (fun s mem x hit =>
        (same s mem x hit).trans (bytes s (List.mem_append_left _ mem) x hit)) at_
    clear bytes pools
    xgo_run
    refine leads_mark lib now own' own (fun s mem t one => (near t (.tail _ one) s mem).symm)
      (K := K) ?map ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?onward
    case map =>
      refine lib.marks_same marks (own'.same
        (w := [(q 0, 8), (r 4 + 18446744073709551568#64, 48)]) ?_ ?_) <;> xgo_side
    case onward =>
      clear marks own own'
      xgo_next v heap ⟨own, bytes, elem, hs', ⟨own', near', freshes'⟩, marks⟩
      replace nodes := nodes heap (r 3) bytes (by simp only [readMemory])
      clear bytes
      have pools := own.join own'
      clear own own'
      replace taken := taken.same (m' := heap) (by region)
      xgo_run
      xgo_keep pools leads_writeUnlock locks with x heap free
      · exact taken.same (by region)
      xgo_run
      xgo_return
      have old (s : Word × Nat) (mem : s ∈ rest) := bytes s (List.mem_append_left _ mem)
      have new (s : Word × Nat) (mem : s ∈ hs') := bytes s (List.mem_append_right _ mem)
      refine ⟨free, (q 0, 8) :: rest, hs', lib.nodes_same nodes ?_, lib.marks_same marks new,
        ?_, ?_, fun s mem => (freshes' s mem).last (pools.held s (List.mem_append_right _ mem))⟩
      · exact List.forall_mem_cons.mpr ⟨by region, old⟩
      · refine List.forall_mem_cons.mpr ⟨fun t mem => ?_, fun s mem t one => ?_⟩
        · exact (pools.away t (List.mem_append_right _ mem) (q 0, 8) (by simp)).symm
        · exact (near' t one s mem).symm
      · refine List.forall_mem_cons.mpr ⟨?_, fun s mem => ?_⟩
        · exact (freshes _ (.head _)).last (now.held _ (by simp))
        · exact (freshes s (.tail _ mem)).last (pools.held s (List.mem_append_left _ mem))
    all_goals xgo_side
  all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
