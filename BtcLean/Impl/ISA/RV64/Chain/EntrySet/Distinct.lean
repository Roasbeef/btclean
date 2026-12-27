import BtcLean.Impl.ISA.RV64.Chain.EntrySet.PointersAt

/-!
  # The nodes of a set of index entries on RV64

  Checked claims:
  * `PointersAt.nodup`: the header and the nodes are at different places.
  * `PointersAt.shown`: the program may read their links.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {ok : Word → Prop} {H : Heap ok} {h : Word} {t : Shape}
  {key : Word → Word} {m : Memory}

/-- The header and the nodes are at different places. -/
theorem PointersAt.nodup (s : PointersAt p H h t key m) : (h :: t.list).Nodup := by
  have all : ((h :: t.list).map fun x => (x, 40)).Pairwise Apart := s.apart
  exact (List.pairwise_map.mp all).imp fun gap => apart_ne gap (by decide) (by decide)

/-- The program may read the links of the header and of the nodes. -/
theorem PointersAt.shown (s : PointersAt p H h t key m) :
    ∀ y ∈ h :: t.list, Shown p.readable 8 (y, 32) := by
  have object := s.object
  refine List.forall_mem_cons.mpr ⟨by region, fun y mem => ?_⟩
  have own := s.own y mem
  region

end BtcLean.Impl.ISA.RV64.Chain
