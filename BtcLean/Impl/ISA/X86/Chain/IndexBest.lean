import BtcLean.Impl.ISA.RV64.Chain.IndexBest
import BtcLean.Impl.ISA.X86.Chain.IndexAdd.EntryLinked
import BtcLean.Impl.ISA.X86.Chain.IndexAdd.LateRegs
import BtcLean.Impl.ISA.X86.Chain.Objects
import BtcLean.Impl.ISA.X86.Chain.Reached
import BtcLean.Impl.ISA.X86.Chain.UintCompare

/-!
  # The status and the best entry in `AddToBlockIndex` of Core on x86-64

  Checked claims:
  * `index_best`: the new entry has the status "valid tree". The pointer to the best entry
    leads to the new entry if this has more work.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding Host hasherImage IndexCover IndexFrame IndexSite
  entryParts EntryRun EntryLinked LateRegs leads_pause handed_back Handed Reached reached bestParts
  leads_uintCompare
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {M b best fs z c : Word}
  {n n' d w : Nat} {ks ks' : List Word} {name : Word → Hash256} {t : Shape} {key : Word → Word}
  {x : BlockHeader} {rest : Branch} {r u : Nat → Word} {m heap : Memory} {g : Flags}
  {gone : List (Word × Nat)}

/-- What the function changes while it updates the status and the best entry. -/
abbrev bestParts (z : Word) (r : Nat → Word) : List (Word × Nat) :=
  [(z + 128#64, 4), (r 2, 8), (r 4 - 328#64, 32)]

set_option maxRecDepth 65536 in
/-- The function sets the status and compares the work with that of the best entry. -/
theorem index_best (site : IndexSite p lib H M b n ks name t key x rest best fs r m)
    (run : EntryLinked p lib H M b n ks name t x rest fs r m z c n' ks' gone d heap)
    (status : readLE heap (z + 128#64) 4 = 0#64) (regs : LateRegs M z r u)
    (u6 : u 6 = z + 80#64) (work : number heap (z + 80#64) 32 = w)
    (slot : readLE heap (r 2) 8 = best) :
    Leads p lib ⟨coreAMD64AddToBlockIndexBase + 686#64, u, g, heap, fs⟩
      (Reached (coreAMD64AddToBlockIndexBase + 722#64) fs fun v out =>
        Changes (bestParts z r) heap out ∧ readLE out (z + 128#64) 4 = 2#64 ∧
          readLE out (r 2) 8 = nextBest m best (z + 40#64) w ∧ LateRegs M z r v) := by
  obtain ⟨u4, u3, u12, u13, u14, df⟩ := regs
  have host := site.host
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨code, _, uint, _, _, _, _, _, _, _, _, _, _⟩ := run.frame
  have same := run.same
  have own := run.own
  have nodeStack : Apart (r 4 - 4568#64, 4576) (z, 200) := (run.fresh.apart site.stackTaken).symm
  have stack := site.stack
  have slotOwn := site.slot
  have slotStack : Apart (r 4 - 4568#64, 4576) (r 2, 8) := site.gap _ (.head _)
  have slotNode : Apart (z, 200) (r 2, 8) := run.fresh.apart site.slotTaken
  have code' := code .addToBlockIndex
  x_run code' 701
  x_run code' 701
  refine leads_pause (known := fun e => Changes [(z + 128#64, 4)] heap e ∧
    Linked p CoreIndexAMD64.image e ∧ Linked p CoreUintAMD64.image e ∧ Frozen (user p) m e ∧
    readLE e (z + 128#64) 4 = 2#64) ⟨by region, code, uint, same, (by x_fact; rfl)⟩ ?_
  clear code' code uint same
  rintro e ⟨stores, code, uint, same, valid⟩
  have work : number e (z + 80#64) 32 = w := by
    rw [← work]
    refine number_same ?_ ?_ ?_ ?_ <;> x_fact
  have slot : readLE e (r 2) 8 = best := by x_fact
  have code' := code .addToBlockIndex
  x_run code'
  have store (v : Nat → Word) (g : Flags) (out : Memory)
      (code : Linked p CoreIndexAMD64.image out)
      (changes : Changes [(z + 128#64, 4), (r 4 - 328#64, 32)] heap out)
      (valid : readLE out (z + 128#64) 4 = 2#64)
      (more : best = 0#64 ∨ number m (best + 40#64) 32 < w) (regs : LateRegs M z r v) :
      Leads p lib ⟨coreAMD64AddToBlockIndexBase + 816#64, v, g, out, fs⟩
        (Reached (coreAMD64AddToBlockIndexBase + 722#64) fs fun v out =>
          Changes (bestParts z r) heap out ∧ readLE out (z + 128#64) 4 = 2#64 ∧
            readLE out (r 2) 8 = nextBest m best (z + 40#64) w ∧ LateRegs M z r v) := by
    have regs' := regs
    obtain ⟨v4, v3, v12, v13, v14, df⟩ := regs'
    have code' := code .addToBlockIndex
    x_run code' 722
    refine leads_pause (known := fun fin => Changes (bestParts z r) heap fin ∧
      readLE fin (z + 128#64) 4 = 2#64 ∧ readLE fin (r 2) 8 = z + 40#64)
      ⟨by region, by x_fact, by x_fact⟩ ?_
    clear code' code
    rintro fin ⟨all, valid, slot⟩
    exact .done ⟨rfl, rfl, all, valid, by rwa [nextBest, ite_eq_left more], regs⟩
  refine leads_branch (fun none => ?_) fun some => ?_
  · exact store _ _ _ code (by region) valid (.inl none) (by constructor <;> x_fact)
  · have ⟨shown, fixed⟩ := (site.bestWork some).user
    have still := fixed_copy (p := user p) same fixed
    have old : number e (best + 40#64) 32 = number m (best + 40#64) 32 := by
      refine number_same ?_ ?_ ?_ ?_ <;> x_fact
    x_run code'
    x_call leads_uintCompare host uint with q out changes result
    have code' := code .addToBlockIndex
    x_run code' 722
    simp only [result, sign_less_iff]
    refine leads_branch (fun less => ?_) fun more => ?_
    · exact store _ _ _ code (by region) (by x_fact) (.inr less) (by constructor <;> x_fact)
    · refine .done ⟨rfl, rfl, by dsimp only; region, by x_fact, ?_, by constructor <;> x_fact⟩
      rw [nextBest, ite_eq_right (not_or.mpr ⟨some, more⟩)]
      x_fact

end BtcLean.Impl.ISA.X86.Chain
