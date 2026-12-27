import BtcLean.Impl.ISA.RV64.Chain.Go.Compare
import BtcLean.Impl.ISA.RV64.Chain.Go.IndexLibrary

/-!
  # The block index of btcd in memory

  The structure blockIndex has the database, the parameters of the network, a
  lock, the map with all nodes and the set of the nodes that the database does
  not have yet.

  Checked claims:
  * `IndexLibrary.look`: `mapaccess1` reads the map of an index that no function
    changes.
  * `bytes_key` and `key_same`: the key of a hash in memory.
  * `hashKey_injective`: two hashes have different keys.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The key of a block in the map. -/
def hashKey (h : Hash256) : List (BitVec 8) := h.bytes.map UInt8.toBitVec

/-- The index at `i` gives the address `f k` for the key `k`. No function changes
its map. -/
structure IndexAt (G : Program) (V : IndexView) (S : Given) (i : Word)
    (f : List (BitVec 8) → Word) (n : Nat) : Prop where
  /-- The object can be read. -/
  shown : Shown G.p.readable 8 (i, 64)
  /-- No function changes the pointer to the map. -/
  own : Within S.I (i + 48#64, 8)
  /-- No function changes the map. -/
  map : ∃ ms, V.nodes S.start (readLE S.start (i + 48#64) 8) ms f n ∧ ∀ s ∈ ms, Within S.I s

variable {G : Program} {S : Given} {V : IndexView} {r : Nat → Word} {m : Memory}
  {f : List (BitVec 8) → Word} {n : Nat} {a : Word} {h : Hash256}

/-- `mapaccess1` reads the map of the index. -/
theorem IndexLibrary.look (lib : IndexLibrary G V) (index : IndexAt G V S a f n)
    (ready : Ready G S r m [(r 2 + 8#64, 24)] [(r 12, 32)] G.deep 0) (type : r 10 = nodesType)
    (map : r 11 = readLE S.start (a + 48#64) 8) (shown : Shown G.p.readable 1 (r 12, 32)) :
    Leads G.p G.lib ⟨0x1d118#64, r, m⟩
      (Returned G ⟨0x1d118#64, r, m⟩ [(r 2 + 8#64, 24)] 0 fun q heap =>
        Shown G.p.readable 8 (q 10, 8) ∧ readLE heap (q 10) 8 = f (keyAt m (r 12) 32)) := by
  obtain ⟨ms, nodes, own⟩ := index.map
  have more := ready.inputs own
  refine lib.find S r m ms f n type ?_ { ready with
    shown := List.forall_mem_cons.mpr ⟨ready.shown _ (.head _), more.shown⟩
    separate := ⟨?_, trivial⟩ } shown
  · rw [map]
    exact lib.nodes_same nodes fun s mem x hit => ready.world.still x (own s mem x hit)
  · intro s mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ready.separate.1 _ (.head _)
    · exact more.separate.1 s mem

/-- The bytes of a hash in memory are its key. -/
theorem bytes_key (bytes : Symbolic.Bytes m a h.bytes) : keyAt m a 32 = hashKey h := by
  refine List.ext_getElem (by simp [keyAt, hashKey, h.2]) fun j one two => ?_
  have lt : j < 32 := by simpa [keyAt] using one
  simp only [keyAt, hashKey, List.getElem_map, List.getElem_range]
  exact bytes j (by rw [h.2]; exact lt)

/-- The same number of bytes at the same place gives the same key. -/
theorem key_same {m' : Memory} (same : Same (a, n) m m') : keyAt m' a n = keyAt m a n :=
  List.map_congr_left fun _ mem => same _ (hits_offset (List.mem_range.mp mem))

/-- Different hashes have different keys. -/
theorem hashKey_injective : Function.Injective hashKey := fun _ _ eq =>
  Subtype.ext (List.map_injective_iff.mpr (fun _ _ => UInt8.toBitVec_inj.mp) eq)

end BtcLean.Impl.ISA.RV64.Go
