import BtcLean.Impl.ISA.RV64.Chain.Go.IndexAt
import BtcLean.Impl.ISA.X86.Chain.Go.Compare
import BtcLean.Impl.ISA.X86.Chain.Go.IndexLibrary

/-!
  # Reading the block index of btcd on x86-64

  The index is the one of the RV64 files.

  Checked claims:
  * `IndexLibrary.look`: `mapaccess1` reads the map of an index that no function
    changes.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given IndexAt IndexView keyAt)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {S : Given} {V : IndexView} {r : Nat → Word} {m : Memory}
  {f : List (BitVec 8) → Word} {n : Nat} {a fs : Word} {g : Flags}

/-- `mapaccess1` reads the map of the index. -/
theorem IndexLibrary.look (lib : IndexLibrary G V) (index : IndexAt G.base V S a f n)
    (ready : Ready G S r m [(r 4 + 8#64, 24)] [(r 1, 32)] G.deep 0) (type : r 0 = nodesType)
    (map : r 3 = readLE S.start (a + 48#64) 8) (shown : Shown (reads G.p) 1 (r 1, 32)) :
    Leads G.p G.lib ⟨0x410b20#64, r, g, m, fs⟩
      (Returned G ⟨0x410b20#64, r, g, m, fs⟩ [(r 4 + 8#64, 24)] 0 fun q heap =>
        Shown (reads G.p) 8 (q 0, 8) ∧ readLE heap (q 0) 8 = f (keyAt m (r 1) 32)) := by
  obtain ⟨ms, nodes, own⟩ := index.map
  have more := ready.inputs own
  refine lib.find S r g m fs ms f n type ?_ { ready with
    shown := List.forall_mem_cons.mpr ⟨ready.shown _ (.head _), more.shown⟩
    separate := ⟨?_, trivial⟩ } shown
  · rw [map]
    exact lib.nodes_same nodes fun s mem x hit => ready.world.still x (own s mem x hit)
  · intro s mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ready.separate.1 _ (.head _)
    · exact more.separate.1 s mem

end BtcLean.Impl.ISA.X86.Go
