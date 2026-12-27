import BtcLean.Impl.ISA.X86.Chain.GetBlockProof
import BtcLean.Impl.ISA.X86.Chain.IndexAdd.EntryLinked
import BtcLean.Impl.ISA.X86.Chain.IndexAdd.LateRegs
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
  # The work of the block in `AddToBlockIndex` of Core on x86-64

  Checked claims:
  * `index_proof`: the function writes the latest time of the branch and then the work of the
    block to the stack.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus.Pow (blockProof)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding Host hasherImage IndexCover IndexFrame IndexSite
  entryParts EntryRun EntryLinked leads_pause handed_back Handed Reached reached
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {M b best fs z c : Word}
  {n n' d : Nat} {ks ks' : List Word} {name : Word → Hash256} {t : Shape} {key : Word → Word}
  {x : BlockHeader} {rest : Branch} {r u : Nat → Word} {m heap : Memory} {g : Flags}
  {gone : List (Word × Nat)}

/-- The program can read the entry of the previous block. -/
theorem IndexSite.tipShown (site : IndexSite p lib H M b n ks name t key x rest best fs r m)
    (new : x.hash ∉ ks.map name) (some : rest ≠ []) : Shown (reads p) 8 (rest.tip, 152) := by
  rcases site.parent new with ⟨_, _, none⟩ | ⟨y, mem, _, tip, _⟩
  · exact absurd none some
  · have shown : Shown (reads p) 8 (y, 200) := (site.table.nodes y mem).shown
    rw [tip]
    region

set_option maxRecDepth 65536 in
/-- The store of the latest time and the work of the block. -/
private theorem time_stored (site : IndexSite p lib H M b n ks name t key x rest best fs r m)
    (run : EntryLinked p lib H M b n ks name t x rest fs r m z c n' ks' gone d heap)
    (status : readLE heap (z + 128#64) 4 = 0#64) (regs : LateRegs M z r u) :
    Leads p lib ⟨coreAMD64AddToBlockIndexBase + 475#64, u, g, heap, fs⟩
      (Reached (coreAMD64AddToBlockIndexBase + 498#64) fs fun v out =>
        EntryLinked p lib H M b n ks name t x rest fs r m z c n' ks' gone d out ∧
          readLE out (z + 128#64) 4 = 0#64 ∧ LateRegs M z r v ∧ v 5 = r 4 - 200#64 ∧
          number out (r 4 - 200#64) 32 = blockProof x.bits) := by
  obtain ⟨u4, u3, u12, u13, u14, df⟩ := regs
  have host := site.host
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have own := run.own
  have nodeStack : Apart (r 4 - 4568#64, 4576) (z, 200) := (run.fresh.apart site.stackTaken).symm
  have stack := site.stack
  have code' := run.frame.code .addToBlockIndex
  x_run code'
  refine leads_pause (known := fun e => Changes [(z + 184#64, 4), (r 4 - 304#64, 8)] heap e ∧
    readLE e (r 4 - 304#64) 8 = 2192786#64) ⟨by region, by x_fact⟩ ?_
  clear code'
  rintro e ⟨stores, ret⟩
  have late : ∀ s ∈ [(z + 184#64, 4), (r 4 - 304#64, 8)], ∃ q ∈ entryParts z r, Part s q :=
    List.forall_mem_cons.mpr ⟨⟨_, .tail _ (.head _), by region⟩,
      List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩⟩
  have run := run.changed site stores (by simpa using ⟨by region, by region⟩) late (by
    simpa using ⟨⟨by region, by region, by region, by region⟩, by region, by region, by region,
      by region⟩)
  have status : readLE e (z + 128#64) 4 = 0#64 := by x_fact
  have ⟨code, header, uint, ones, one, _, _, _, _, _, _, _, _⟩ := run.frame
  have bits : readLE e (z + 40#64 + 132#64) 4 = x.bits.toBitVec.setWidth 64 := by
    rw [BitVec.add_assoc]
    exact run.fields.bits
  clear stores late
  x_call (leads_getBlockProof (bits := x.bits) host header uint ones one) with q out changes result
  obtain ⟨_, proof⟩ := result
  rw [← sub_literal _ (b := 200) (c := 18446744073709551416) rfl] at proof changes
  have late : ∀ s ∈ [(r 4 - 200#64, 32), (r 4 + 18446744073709550680#64, 632)],
      ∃ q ∈ entryParts z r, Part s q := List.forall_mem_cons.mpr ⟨⟨_, .head _, by region⟩,
    List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩⟩
  have run := run.changed site changes (by simpa using ⟨by region, by region⟩) late (by
    simpa using ⟨⟨by region, by region, by region, by region⟩, by region, by region, by region,
      by region⟩)
  exact .done ⟨rfl, rfl, run, by x_fact, by constructor <;> x_fact, by x_fact, proof⟩

set_option maxRecDepth 65536 in
/-- The function writes the latest time of the branch and calculates the work of the block. -/
theorem index_proof (site : IndexSite p lib H M b n ks name t key x rest best fs r m)
    (new : x.hash ∉ ks.map name)
    (run : EntryLinked p lib H M b n ks name t x rest fs r m z c n' ks' gone d heap)
    (status : readLE heap (z + 128#64) 4 = 0#64) (regs : LateRegs M z r u) :
    Leads p lib ⟨coreAMD64AddToBlockIndexBase + 448#64, u, g, heap, fs⟩
      (Reached (coreAMD64AddToBlockIndexBase + 498#64) fs fun v out =>
        EntryLinked p lib H M b n ks name t x rest fs r m z c n' ks' gone d out ∧
          readLE out (z + 128#64) 4 = 0#64 ∧ LateRegs M z r v ∧ v 5 = r 4 - 200#64 ∧
          number out (r 4 - 200#64) 32 = blockProof x.bits) := by
  obtain ⟨u4, u3, u12, u13, u14, df⟩ := regs
  have host := site.host
  have own := run.own
  have previous := run.previous
  have time := run.fields.time
  have code' := run.frame.code .addToBlockIndex
  rcases rest with _ | ⟨⟨y, h⟩, rest⟩
  · rw [Branch.tip] at previous
    x_run code' 475
    exact time_stored site run status (by constructor <;> x_fact)
  · have shown : Shown (reads p) 8 (y, 152) := site.tipShown new (List.cons_ne_nil _ _)
    have some : y ≠ 0#64 := host.live (by region)
    rw [show Branch.tip ((y, h) :: rest) = y from rfl] at previous
    x_run code' 475
    refine leads_branch (fun zero => absurd zero some) fun _ => ?_
    x_run code' 475
    exact time_stored site run status (by constructor <;> x_fact)

end BtcLean.Impl.ISA.X86.Chain
