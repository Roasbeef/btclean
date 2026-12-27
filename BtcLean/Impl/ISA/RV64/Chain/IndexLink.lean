import BtcLean.Impl.ISA.RV64.Chain.BuildSkip
import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.EntryLinked
import BtcLean.Impl.ISA.RV64.Chain.IndexFind
import BtcLean.Impl.ISA.RV64.Chain.SetGrow

/-!
  # The links of the new entry in `AddToBlockIndex` of Core on RV64

  Checked claims:
  * `index_link`: the function writes the previous entry, the height and the entry further
    back.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {M b best cell z c : Word}
  {n n' d : Nat} {ks ks' : List Word} {name : Word → Hash256} {t : Shape} {key : Word → Word}
  {x : BlockHeader} {rest : Branch} {r u : Nat → Word} {m heap : Memory}
  {gone : List (Word × Nat)}

/-- The height of the next entry in 32 bits. -/
private theorem next_height {k : Nat} (small : k + 1 < 2 ^ 31) :
    ((((((((BitVec.ofNat 64 k : Word).setWidth 32).signExtend 64 + 1#64).setWidth 32).signExtend
      64) >>> 0).setWidth 32).setWidth 64) = BitVec.ofNat 64 (k + 1) := by
  have one : (BitVec.ofNat 64 k + 1#64 : Word) = BitVec.ofNat 64 (k + 1) :=
    (BitVec.ofNat_add ..).symm
  rw [low_extended, narrow_ofNat, signed_small (by omega), one, narrow_ofNat]
  refine BitVec.eq_of_toNat_eq ?_
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 65536 in
/-- The function links the new entry to the branch. -/
theorem index_link (site : IndexSite p lib H M b n ks name t key x rest best cell r m)
    (run : EntryRun p lib H M b n ks name t x cell r m z c n' ks' gone d heap)
    (fields : EntryFields z x heap) (named : readLE heap (z + 40#64) 8 = z + 8#64)
    (previous : readLE heap (z + 48#64) 8 = 0#64) (skip : readLE heap (z + 56#64) 8 = 0#64)
    (height : readLE heap (z + 64#64) 4 = 0#64) (status : readLE heap (z + 128#64) 4 = 0#64)
    (saved : readLE heap (r 2 - 320#64) 8 = z + 40#64) (regs : LateRegs cell M z r u)
    (parent : Parent rest (u 10)) :
    Leads p lib ⟨coreRV64AddToBlockIndexBase + 362#64, u, heap⟩
      (Reached (coreRV64AddToBlockIndexBase + 390#64) fun v out =>
        EntryLinked p lib H M b n ks name t x rest cell r m z c n' ks' gone d out ∧
          readLE out (z + 128#64) 4 = 0#64 ∧ LateRegs cell M z r v) := by
  obtain ⟨u2, u18, u19, u20, u21, u22, kept⟩ := regs
  have ⟨host, code, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := run.frame
  have own := run.own
  have nodeStack : Apart (r 2 - 5088#64, 5088) (z, 200) := (run.fresh.apart site.stackTaken).symm
  have stack := site.stack
  have chain := site.chain.frozen run.same
  have code' := code .addToBlockIndex
  obtain ⟨a, u10⟩ : ∃ a, u 10 = a := ⟨_, rfl⟩
  rw [u10] at parent
  rcases parent with ⟨rfl, rfl⟩ | ⟨some, more, tip⟩
  · rv_run code' 390
    exact reached ⟨⟨run, fields, named, previous, .inl skip, height, saved⟩, status,
      ⟨u2, u18, u19, u20, u21, u22, kept⟩⟩
  · obtain ⟨⟨y, h⟩, rest, rfl⟩ := List.exists_cons_of_ne_nil more
    obtain rfl : y = a + 40#64 := tip
    have entry := chain.1
    have move : a + 40#64 + 24#64 = a + 64#64 := by rw [BitVec.add_assoc]; rfl
    have links : Shown p.readable 8 (a + 40#64, 28) := entry.links.shown
    have level := entry.height
    have small := site.small
    rw [List.length_cons] at small
    rw [move] at level
    rv_run code' 390
    rw [ite_eq_right some]
    rv_run code' 390
    refine leads_pause (known := fun e => Changes [(z + 48#64, 20)] heap e ∧ Host p lib cell e ∧
      Linked p CoreHeaderRV64.image e ∧ BranchAt p ((a + 40#64, h) :: rest) e ∧
      readLE e (z + 40#64 + 8#64) 8 = Branch.tip ((a + 40#64, h) :: rest) ∧
      readLE e (z + 40#64 + 24#64) 4 = BitVec.ofNat 64 ((a + 40#64, h) :: rest).length ∧
      readLE e (z + 40#64 + 16#64) 8 = 0#64)
      ⟨by region, by assumption, by assumption, by assumption, (by rv_fact; rfl), ?_, by rv_fact⟩ ?_
    · rv_fact
      exact next_height small
    rintro e ⟨stores, host, code, chain, link, height, none⟩
    have keep := host.keep
    have small := site.small
    rv_call (leads_buildSkip (rest := (a + 40#64, h) :: rest)) host code with q out changes skip
    rw [show z + 40#64 + 8#64 = z + 48#64 by rw [BitVec.add_assoc]; rfl] at link
    rw [show z + 40#64 + 24#64 = z + 64#64 by rw [BitVec.add_assoc]; rfl] at height
    rw [show z + 40#64 + 16#64 = z + 56#64 by rw [BitVec.add_assoc]; rfl] at skip changes
    rw [ite_eq_right (List.cons_ne_nil _ _)] at skip
    have first : ∀ s ∈ [(z + 48#64, 20)], ∃ q ∈ lateParts M z t r, Part s q :=
      List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), by region⟩
    have second : ∀ s ∈ [(r 2 - 320#64 - 80#64, 80), (z + 56#64, 8)],
        ∃ q ∈ lateParts M z t r, Part s q := List.forall_mem_cons.mpr ⟨⟨_, .head _, by region⟩,
      List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), by region⟩⟩
    have run := run.step site (run.stores site stores first)
      (changes_frozen stores (by simpa using by region)) first
    have run := run.step site (run.stores site changes second)
      (changes_frozen changes (by simpa using ⟨by region, by region⟩)) second
    refine reached ⟨⟨run, fields.copied ?_ ?_, by rv_fact, by rv_fact, .inr skip, by rv_fact,
      by rv_fact⟩, by rv_fact, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_fact, by rv_keeps⟩⟩
    · exact copy_keep (changes_copy stores (by simpa using by region)) changes
        (by simpa using ⟨by region, by region⟩)
    · exact copy_keep (changes_copy stores (by simpa using by region)) changes
        (by simpa using ⟨by region, by region⟩)

end BtcLean.Impl.ISA.RV64.Chain
