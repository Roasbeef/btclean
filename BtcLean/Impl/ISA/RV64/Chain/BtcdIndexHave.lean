import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdIndexRead
import BtcLean.Impl.ISA.RV64.Chain.Go.IndexLook

/-!
  # The function HaveBlock of btcd's block index

  It looks for a node with the given hash. The answer is yes if there is such a node and bit 0
  of its status says that the database has the block.

  Checked claims:
  * `leads_haveNone`: the answer is no if the index does not have the hash.
  * `leads_haveNode`: for a node, the answer is bit 0 of its status.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {r : Nat → Word} {m : Memory}
  {f : List (BitVec 8) → Word} {n : Nat} {x : Word}

/-- `mapaccess2` reads the map of an index that no function changes. -/
private theorem look_index (look : IndexLook G V) (lib : IndexLibrary G V) {a : Word}
    (index : IndexAt G V S a f n)
    (ready : Ready G S r m [(r 2 + 8#64, 24)] [(r 12, 32)] G.deep 0) (type : r 10 = nodesType)
    (map : r 11 = readLE S.start (a + 48#64) 8) (shown : Shown G.p.readable 1 (r 12, 32)) :
    Leads G.p G.lib ⟨0x1d390#64, r, m⟩
      (Returned G ⟨0x1d390#64, r, m⟩ [(r 2 + 8#64, 24)] 0 fun q heap =>
        Shown G.p.readable 8 (q 10, 8) ∧ readLE heap (q 10) 8 = f (keyAt m (r 12) 32) ∧
          q 11 = if f (keyAt m (r 12) 32) = 0#64 then 0#64 else 1#64) := by
  obtain ⟨ms, nodes, own⟩ := index.map
  have more := ready.inputs own
  refine look S r m ms f n type ?_ { ready with
    shown := List.forall_mem_cons.mpr ⟨ready.shown _ (.head _), more.shown⟩
    separate := ⟨?_, trivial⟩ } shown
  · rw [map]
    exact lib.nodes_same nodes fun s mem x hit => ready.world.still x (own s mem x hit)
  · intro s mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ready.separate.1 _ (.head _)
    · exact more.separate.1 s mem

set_option maxRecDepth 65536 in
/-- The index does not have the hash at X11. -/
theorem leads_haveNone (look : IndexLook G V) (lib : IndexLibrary G V)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdIndexRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 16), (r 10 + 40#64, 4)] [(r 11, 32)] (G.deep + 48) 0)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16))
    (lock : Owned G.p.readable G.p.writable 4 (r 10 + 40#64, 4))
    (free : readLE m (r 10 + 40#64) 4 = 0#64) (index : IndexAt G V S (r 10) f n)
    (key : Shown G.p.readable 1 (r 11, 32)) (none : f (keyAt m (r 11) 32) = 0#64) :
    Leads G.p G.lib ⟨btcdRV64IndexHaveBase, r, m⟩
      (Returned G ⟨btcdRV64IndexHaveBase, r, m⟩ [(r 2 + 8#64, 16), (r 10 + 40#64, 4)] 0
        fun q heap => q 10 = 0#64 ∧ readLE heap (r 10 + 40#64) 4 = 0#64) := by
  have shown := index.shown
  have own := index.own
  go_start 48
  go_run
  go_call look_index look lib index with q heap ⟨place, value, found⟩
  replace found : q 11 = 0#64 := by
    rw [found, ite_eq_left]
    exact (congrArg f (key_same (by region))).trans none
  go_run
  go_return
  exact ⟨trivial, by simp only [readMemory]; decide⟩

/-- The answer for a node with the status `w`. -/
def dataWord (w : Word) : Word := if w &&& 1#64 = 0#64 then 0#64 else 1#64

set_option maxRecDepth 65536 in
/-- The index has the node `x` for the hash at X11. -/
theorem leads_haveNode (look : IndexLook G V) (lib : IndexLibrary G V)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdIndexRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 16), (r 10 + 40#64, 4)] [(r 11, 32), (x + 112#64, 1)]
      (G.deep + 48) 0)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16))
    (lock : Owned G.p.readable G.p.writable 4 (r 10 + 40#64, 4))
    (free : readLE m (r 10 + 40#64) 4 = 0#64) (index : IndexAt G V S (r 10) f n)
    (key : Shown G.p.readable 1 (r 11, 32)) (node : f (keyAt m (r 11) 32) = x) (some : x ≠ 0#64)
    (byte : Shown G.p.readable 1 (x + 112#64, 1)) :
    Leads G.p G.lib ⟨btcdRV64IndexHaveBase, r, m⟩
      (Returned G ⟨btcdRV64IndexHaveBase, r, m⟩ [(r 2 + 8#64, 16), (r 10 + 40#64, 4)] 0
        fun q heap => q 10 = dataWord (readLE m (x + 112#64) 1) ∧
          readLE heap (r 10 + 40#64) 4 = 0#64) := by
  have shown := index.shown
  have own := index.own
  go_start 48
  go_run
  go_call look_index look lib index with q heap ⟨place, value, found⟩
  have same : readLE heap (q 10) 8 = x :=
    value.trans ((congrArg f (key_same (by region))).trans node)
  replace found : q 11 = 1#64 := by
    rw [found, ite_eq_right]
    rwa [← value, same]
  clear value
  go_run
  go_return
  refine ⟨?_, by simp only [readMemory]; decide⟩
  unfold dataWord
  generalize readLE m (x + 112#64) 1 &&& 1#64 = w
  by_cases zero : w = 0#64
  · rw [zero]
    rfl
  · rw [ite_eq_right zero, ite_eq_left]
    exact Nat.pos_of_ne_zero fun no => zero (BitVec.eq_of_toNat_eq no)

end BtcLean.Impl.ISA.RV64.Chain
