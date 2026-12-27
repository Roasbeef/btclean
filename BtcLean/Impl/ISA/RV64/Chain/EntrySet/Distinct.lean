import BtcLean.Impl.ISA.RV64.Chain.EntrySet.NodesAt
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.TableAt

/-!
  # The nodes of a set of index entries on RV64

  Checked claims:
  * `NodesAt.nodup`: the header and the nodes are at different places.
  * `NodesAt.shown`: the program may read their links.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {ok : Word → Prop} {H : Heap ok} {h : Word} {t : Shape}
  {key : Word → Word} {m : Memory}

/-- The header and the nodes are at different places. -/
theorem NodesAt.nodup (s : NodesAt p H h t key m) : (h :: t.list).Nodup := by
  have all : ((h :: t.list).map fun x => (x, 40)).Pairwise Apart := s.apart
  exact (List.pairwise_map.mp all).imp fun gap => apart_ne gap (by decide) (by decide)

/-- The program may read the links of the header and of the nodes. -/
theorem NodesAt.shown (s : NodesAt p H h t key m) :
    ∀ y ∈ h :: t.list, Shown p.readable 8 (y, 32) := by
  have object := s.object
  refine List.forall_mem_cons.mpr ⟨by region, fun y mem => ?_⟩
  have own := s.own y mem
  region

end BtcLean.Impl.ISA.RV64.Chain
