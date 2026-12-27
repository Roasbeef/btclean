import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.EntryLinked
import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.LateRegs
import BtcLean.Impl.ISA.Symbolic.Limbs

/-!
  # The work of the previous entry in `AddToBlockIndex` of Core on RV64

  Checked claims:
  * `index_total`: the function copies the work of the branch below the new entry to the
    stack. An empty branch has no work.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus.Pow (coreChainWork)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {M b best cell z c : Word}
  {n n' d : Nat} {ks ks' : List Word} {name : Word → Hash256} {t : Shape} {key : Word → Word}
  {x : BlockHeader} {rest : Branch} {r u : Nat → Word} {m heap : Memory}
  {gone : List (Word × Nat)}

/-- The program can read the entry of the previous block. -/
theorem IndexSite.tipShown (site : IndexSite p lib H M b n ks name t key x rest best cell r m)
    (new : x.hash ∉ ks.map name) (some : rest ≠ []) : Shown p.readable 8 (rest.tip, 152) := by
  rcases site.parent new with ⟨_, _, none⟩ | ⟨y, mem, _, tip, _⟩
  · exact absurd none some
  · have shown := (site.table.nodes y mem).shown
    rw [tip]
    region

set_option maxRecDepth 65536 in
/-- The copy of the work of the previous entry. -/
private theorem copy_total {y : Word} {h : BlockHeader}
    (site : IndexSite p lib H M b n ks name t key x ((y, h) :: rest) best cell r m)
    (run : EntryLinked p lib H M b n ks name t x ((y, h) :: rest) cell r m z c n' ks' gone d heap)
    (status : readLE heap (z + 128#64) 4 = 0#64) (regs : LateRegs cell M z r u) (u11 : u 11 = y) :
    Leads p lib ⟨coreRV64AddToBlockIndexBase + 412#64, u, heap⟩
      (Reached (coreRV64AddToBlockIndexBase + 432#64) fun v out =>
        EntryLinked p lib H M b n ks name t x ((y, h) :: rest) cell r m z c n' ks' gone d out ∧
          readLE out (z + 128#64) 4 = 0#64 ∧ LateRegs cell M z r v ∧ v 9 = r 2 - 264#64 ∧
          number out (r 2 - 264#64) 32 = coreChainWork (h :: rest.headers)) := by
  obtain ⟨u2, u18, u19, u20, u21, u22, kept⟩ := regs
  have ⟨host, code, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := run.frame
  have own := run.own
  have nodeStack : Apart (r 2 - 5088#64, 5088) (z, 200) := (run.fresh.apart site.stackTaken).symm
  have stack := site.stack
  have chain := site.chain.frozen run.same
  have code' := code .addToBlockIndex
  rv_run code'
  refine leads_pause (known := fun e => Changes [(z + 184#64, 4)] heap e ∧
      Host p lib cell e ∧ BranchAt p ((y, h) :: rest) e)
      ⟨by region, by assumption, by assumption⟩ ?_
  rintro e ⟨stores, host, chain⟩
  have late : ∀ s ∈ [(z + 184#64, 4)], ∃ q ∈ entryParts z r, Part s q :=
    List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), by region⟩
  have run := run.changed site stores (by simpa using by region) late (by
    simpa using ⟨by region, by region, by region, by region⟩)
  have status : readLE e (z + 128#64) 4 = 0#64 := by rv_fact
  have ⟨shown, fixed⟩ : Given p 4 (y + 40#64, 32) := chain.1.total
  have work := chain.1.work
  have keep := host.keep
  rv_call (leads_copy (n := 32) (al := 4) (be := 8) host.bytes) with q out changes copied
  obtain ⟨_, copied⟩ := copied
  have late : ∀ s ∈ [(r 2 + 18446744073709551352#64, 32), (r 2 - 320#64 - 4096#64, 4096)],
      ∃ q ∈ entryParts z r, Part s q := List.forall_mem_cons.mpr ⟨⟨_, .head _, by region⟩,
    List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩⟩
  have run := run.changed site changes (by simpa using ⟨by region, by region⟩) late (by
    simpa using ⟨⟨by region, by region, by region, by region⟩, by region, by region, by region,
      by region⟩)
  refine reached ⟨run, by rv_fact, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_keeps⟩, by rv_fact, (number_same (m := e) (a := y + 40#64) ?_ ?_ ?_ ?_).trans
      work⟩
  all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The function writes the latest time of the branch and copies the work below the entry. -/
theorem index_total (site : IndexSite p lib H M b n ks name t key x rest best cell r m)
    (new : x.hash ∉ ks.map name)
    (run : EntryLinked p lib H M b n ks name t x rest cell r m z c n' ks' gone d heap)
    (status : readLE heap (z + 128#64) 4 = 0#64) (regs : LateRegs cell M z r u) :
    Leads p lib ⟨coreRV64AddToBlockIndexBase + 390#64, u, heap⟩
      (Reached (coreRV64AddToBlockIndexBase + 432#64) fun v out =>
        EntryLinked p lib H M b n ks name t x rest cell r m z c n' ks' gone d out ∧
          readLE out (z + 128#64) 4 = 0#64 ∧ LateRegs cell M z r v ∧ v 9 = r 2 - 264#64 ∧
          number out (r 2 - 264#64) 32 = coreChainWork rest.headers) := by
  obtain ⟨u2, u18, u19, u20, u21, u22, kept⟩ := regs
  have ⟨host, code, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := run.frame
  have own := run.own
  have nodeStack : Apart (r 2 - 5088#64, 5088) (z, 200) := (run.fresh.apart site.stackTaken).symm
  have stack := site.stack
  have chain := site.chain.frozen run.same
  have previous := run.previous
  have time := run.fields.time
  have code' := code .addToBlockIndex
  rcases rest with _ | ⟨⟨y, h⟩, rest⟩
  · rw [Branch.tip] at previous
    rv_run code' 432
    rv_run code' 432
    refine leads_pause (known := fun e => Changes [(z + 184#64, 4), (r 2 - 264#64, 32)] heap e ∧
      number e (r 2 - 264#64) 32 = 0)
      ⟨by region, number_word (by decide) (by rv_fact) (by rv_fact) (by rv_fact)
        (by rv_fact)⟩ ?_
    rintro e ⟨stores, zero⟩
    have late : ∀ s ∈ [(z + 184#64, 4), (r 2 - 264#64, 32)], ∃ q ∈ entryParts z r, Part s q :=
      List.forall_mem_cons.mpr ⟨⟨_, .tail _ (.head _), by region⟩,
        List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩⟩
    have run := run.changed site stores (by simpa using ⟨by region, by region⟩) late (by
      simpa using ⟨⟨by region, by region, by region, by region⟩, by region, by region, by region,
        by region⟩)
    exact reached ⟨run, by rv_fact, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_keeps⟩, by rv_fact, zero⟩
  · have some : y ≠ 0#64 := chain.live host (List.cons_ne_nil _ _)
    have shown : Shown p.readable 8 (y, 152) := site.tipShown new (List.cons_ne_nil _ _)
    rw [show Branch.tip ((y, h) :: rest) = y from rfl] at previous
    rv_run code' 432
    rw [ite_eq_right some]
    rv_run code' 412
    refine leads_branch (fun _ => ?_) fun _ => ?_
    · rv_run code' 412
      exact copy_total site run status ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_fact, by rv_keeps⟩ (by rv_fact)
    · exact copy_total site run status ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_fact, by rv_keeps⟩ (by rv_fact)

end BtcLean.Impl.ISA.RV64.Chain
