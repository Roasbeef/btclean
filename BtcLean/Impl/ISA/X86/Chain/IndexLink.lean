import BtcLean.Impl.ISA.X86.Chain.BuildSkip
import BtcLean.Impl.ISA.X86.Chain.IndexAdd.EntryLinked
import BtcLean.Impl.ISA.X86.Chain.IndexFind

/-!
  # The links of the new entry in `AddToBlockIndex` of Core on x86-64

  Checked claims:
  * `index_link`: the function writes the previous entry, the height and the entry further
    back.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding Host hasherImage IndexCover IndexFrame IndexSite
  entryParts EntryRun EntryLinked LateRegs leads_pause handed_back Handed
  Reached reached
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {M b best fs z c : Word}
  {n n' d : Nat} {ks ks' : List Word} {name : Word → Hash256} {t : Shape} {key : Word → Word}
  {x : BlockHeader} {rest : Branch} {r u : Nat → Word} {m heap : Memory} {g : Flags}
  {gone : List (Word × Nat)}

/-- The height of the next entry in 32 bits. -/
private theorem next_height {k : Nat} (small : k + 1 < 2 ^ 31) :
    ((((BitVec.ofNat 64 k : Word).setWidth 32 + 1#32).setWidth 64 >>> 0).setWidth 32).setWidth 64 =
      BitVec.ofNat 64 (k + 1) := by
  refine BitVec.eq_of_toNat_eq ?_
  simp only [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 65536 in
/-- The function links the new entry to the branch. -/
theorem index_link (site : IndexSite p lib H M b n ks name t key x rest best fs r m)
    (run : EntryRun p lib H M b n ks name t x fs r m z c n' ks' gone d heap)
    (fields : EntryFields z x heap) (named : readLE heap (z + 40#64) 8 = z + 8#64)
    (previous : readLE heap (z + 48#64) 8 = 0#64) (skip : readLE heap (z + 56#64) 8 = 0#64)
    (height : readLE heap (z + 64#64) 4 = 0#64) (status : readLE heap (z + 128#64) 4 = 0#64)
    (saved : readLE heap (r 4 - 272#64) 8 = z + 40#64) (regs : LateRegs M z r u)
    (parent : Parent rest (u 0)) :
    Leads p lib ⟨coreAMD64AddToBlockIndexBase + 417#64, u, g, heap, fs⟩
      (Reached (coreAMD64AddToBlockIndexBase + 448#64) fs fun v out =>
        EntryLinked p lib H M b n ks name t x rest fs r m z c n' ks' gone d out ∧
          readLE out (z + 128#64) 4 = 0#64 ∧ LateRegs M z r v) := by
  obtain ⟨u4, u3, u12, u13, u14, df⟩ := regs
  have host := site.host
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have own := run.own
  have nodeStack : Apart (r 4 - 4568#64, 4576) (z, 200) := (run.fresh.apart site.stackTaken).symm
  have stack := site.stack
  have chain := site.chain.frozen run.same
  have code' := run.frame.code .addToBlockIndex
  have header := run.frame.header
  obtain ⟨a, u0⟩ : ∃ a, u 0 = a := ⟨_, rfl⟩
  rw [u0] at parent
  rcases parent with ⟨rfl, rfl⟩ | ⟨some, more, tip⟩
  · x_run code' 448
    refine .done ⟨rfl, rfl, ⟨run, fields, named, previous, .inl skip, height, saved⟩, status, ?_⟩
    constructor <;> x_fact
  · obtain ⟨⟨y, h⟩, rest, rfl⟩ := List.exists_cons_of_ne_nil more
    obtain rfl : y = a + 40#64 := tip
    have entry := chain.1
    have move : a + 40#64 + 24#64 = a + 64#64 := by rw [BitVec.add_assoc]; rfl
    have links : Shown (reads p) 8 (a + 40#64, 28) := entry.links.shown
    have level := entry.height
    have small := site.small
    rw [List.length_cons] at small
    rw [move] at level
    x_run code' 448
    refine leads_branch (fun zero => absurd zero some) fun _ => ?_
    x_run code' 448
    refine leads_pause (known := fun e => Changes [(z + 48#64, 8), (z + 64#64, 4),
      (r 4 - 304#64, 8)] heap e ∧ Linked p CoreHeaderAMD64.image e ∧
      BranchAt (user p) ((a + 40#64, h) :: rest) e ∧
      readLE e (z + 40#64 + 8#64) 8 = Branch.tip ((a + 40#64, h) :: rest) ∧
      readLE e (z + 40#64 + 24#64) 4 = BitVec.ofNat 64 ((a + 40#64, h) :: rest).length ∧
      readLE e (r 4 - 304#64) 8 = 2192736#64)
      ⟨by region, header, chain, (by x_fact; rfl), ?_, by x_fact⟩ ?_
    · x_fact
      exact next_height small
    clear header chain code' entry links
    rintro e ⟨stores, header, chain, link, height, ret⟩
    have small := site.small
    x_call (leads_buildSkip (rest := (a + 40#64, h) :: rest) host header) with q out changes skip
    rw [show z + 40#64 + 8#64 = z + 48#64 by rw [BitVec.add_assoc]; rfl] at link
    rw [show z + 40#64 + 24#64 = z + 64#64 by rw [BitVec.add_assoc]; rfl] at height
    rw [ite_eq_right (List.cons_ne_nil _ _)] at skip
    have first : ∀ s ∈ [(z + 48#64, 8), (z + 64#64, 4), (r 4 - 304#64, 8)],
        ∃ q ∈ entryParts z r, Part s q := by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨⟨_, .tail _ (.head _), by region⟩, ⟨_, .tail _ (.head _), by region⟩,
        ⟨_, .head _, by region⟩⟩
    have second : ∀ s ∈ [(r 4 + 18446744073709551256#64, 56), (z + 56#64, 8)],
        ∃ q ∈ entryParts z r, Part s q := List.forall_mem_cons.mpr ⟨⟨_, .head _, by region⟩,
      List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), by region⟩⟩
    have run := run.step site (run.stores site stores first) (changes_frozen (p := user p) stores
      (by simpa using ⟨by region, by region, by region⟩)) first
    have run := run.step site (run.stores site changes second) (changes_frozen (p := user p)
      changes (by simpa using ⟨by region, by region⟩)) second
    refine .done ⟨rfl, rfl, ⟨run, fields.copied ?_ ?_, by x_fact, by x_fact, .inr skip,
      by x_fact, by x_fact⟩, by x_fact, by constructor <;> x_fact⟩
    · exact copy_keep (changes_copy stores (by simpa using ⟨by region, by region, by region⟩))
        changes (by simpa using ⟨by region, by region⟩)
    · exact copy_keep (changes_copy stores (by simpa using ⟨by region, by region, by region⟩))
        changes (by simpa using ⟨by region, by region⟩)

end BtcLean.Impl.ISA.X86.Chain
