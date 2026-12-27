import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.EntryLinked
import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.LateRegs
import BtcLean.Impl.ISA.RV64.Chain.UintCompare
import BtcLean.Impl.ISA.Symbolic.Limbs

/-!
  # The status and the best entry in `AddToBlockIndex` of Core on RV64

  Checked claims:
  * `index_best`: the new entry has the status "valid tree". The pointer to the best entry
    leads to the new entry if this has more work.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {M b best cell z c : Word}
  {n n' d w : Nat} {ks ks' : List Word} {name : Word → Hash256} {t : Shape} {key : Word → Word}
  {x : BlockHeader} {rest : Branch} {r u : Nat → Word} {m heap : Memory}
  {gone : List (Word × Nat)}

/-- The best entry once there is the entry `a` with the work `w`. -/
def nextBest (m : Memory) (best a : Word) (w : Nat) : Word :=
  if best = 0#64 ∨ number m (best + 40#64) 32 < w then a else best

/-- What the function changes while it updates the status and the best entry. -/
abbrev bestParts (z : Word) (r : Nat → Word) : List (Word × Nat) :=
  [(z + 128#64, 4), (r 12, 8), (r 2 - 352#64, 32)]

/-- The result of the comparison is negative for a smaller first number. -/
private theorem order_lt_iff (a b : Nat) : (order a b).toInt < 0 ↔ a < b := by
  rw [order]
  split_ifs with one two
  · exact iff_of_true (by decide) one
  · exact iff_of_false (by decide) one
  · exact iff_of_false (by decide) one

set_option maxRecDepth 65536 in
/-- The function sets the status and compares the work with that of the best entry. -/
theorem index_best (site : IndexSite p lib H M b n ks name t key x rest best cell r m)
    (run : EntryLinked p lib H M b n ks name t x rest cell r m z c n' ks' gone d heap)
    (status : readLE heap (z + 128#64) 4 = 0#64) (regs : LateRegs cell M z r u)
    (u10 : u 10 = z + 80#64) (work : number heap (z + 80#64) 32 = w)
    (slot : readLE heap (r 12) 8 = best) :
    Leads p lib ⟨coreRV64AddToBlockIndexBase + 554#64, u, heap⟩
      (Reached (coreRV64AddToBlockIndexBase + 590#64) fun v out =>
        Changes (bestParts z r) heap out ∧ readLE out (z + 128#64) 4 = 2#64 ∧
          readLE out (r 12) 8 = nextBest m best (z + 40#64) w ∧ LateRegs cell M z r v) := by
  obtain ⟨u2, u18, u19, u20, u21, u22, kept⟩ := regs
  have ⟨host, code, _, uint, _, _, _, _, _, _, _, _, _, _, _, _⟩ := run.frame
  have keep := host.keep
  have same := run.same
  have own := run.own
  have nodeStack : Apart (r 2 - 5088#64, 5088) (z, 200) := (run.fresh.apart site.stackTaken).symm
  have stack := site.stack
  have slotOwn := site.slot
  have slotStack : Apart (r 2 - 5088#64, 5088) (r 12, 8) := site.gap _ (.head _)
  have slotNode : Apart (z, 200) (r 12, 8) := run.fresh.apart site.slotTaken
  have code' := code .addToBlockIndex
  rv_run code' 566
  rv_run code' 566
  refine leads_pause (known := fun e => Changes [(z + 128#64, 4)] heap e ∧ Host p lib cell e ∧
    Linked p CoreIndexRV64.image e ∧ Linked p CoreUintRV64.image e ∧ Frozen p m e ∧
    readLE e (z + 128#64) 4 = 2#64)
    ⟨by region, by assumption, by assumption, by assumption, by assumption, (by rv_fact; rfl)⟩ ?_
  rintro e ⟨stores, host, code, uint, same, valid⟩
  have work : number e (z + 80#64) 32 = w := by
    rw [← work]
    refine number_same ?_ ?_ ?_ ?_ <;> rv_fact
  have slot : readLE e (r 12) 8 = best := by rv_fact
  have code' := code .addToBlockIndex
  rv_run code'
  have store (v : Nat → Word) (out : Memory) (code : Linked p CoreIndexRV64.image out)
      (changes : Changes [(z + 128#64, 4), (r 2 - 352#64, 32)] heap out)
      (valid : readLE out (z + 128#64) 4 = 2#64)
      (more : best = 0#64 ∨ number m (best + 40#64) 32 < w) (regs : LateRegs cell M z r v) :
      Leads p lib ⟨coreRV64AddToBlockIndexBase + 662#64, v, out⟩
        (Reached (coreRV64AddToBlockIndexBase + 590#64) fun v out =>
          Changes (bestParts z r) heap out ∧ readLE out (z + 128#64) 4 = 2#64 ∧
            readLE out (r 12) 8 = nextBest m best (z + 40#64) w ∧ LateRegs cell M z r v) := by
    obtain ⟨v2, v18, v19, v20, v21, v22, kept'⟩ := regs
    have code' := code .addToBlockIndex
    rv_run code' 590
    refine reached ⟨by region, by rv_fact, ?_, ⟨v2, v18, v19, v20, v21, v22, kept'⟩⟩
    rw [nextBest, ite_eq_left more]
    rv_fact
  refine leads_branch (fun none => ?_) fun some => ?_
  · refine store _ _ code (by region) valid (.inl none) ⟨by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
  · have ⟨shown, fixed⟩ := site.bestWork some
    rv_run code'
    rv_call leads_uintCompare host uint with q out changes result
    have still := fixed_copy run.same fixed
    have old : number e (best + 40#64) 32 = number m (best + 40#64) 32 := by
      refine number_same ?_ ?_ ?_ ?_ <;> rv_fact
    rw [old, work] at result
    have code' := code .addToBlockIndex
    rv_run code' 590
    refine leads_branch (fun less => ?_) fun more => ?_
    · exact store _ _ code (by region) (by rv_fact) (.inr
        ((order_lt_iff _ _).mp less)) ⟨by rv_fact, by rv_fact, by rv_fact,
        by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
    · refine reached ⟨by region, by rv_fact, ?_, ⟨by rv_fact, by rv_fact, by rv_fact,
        by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩⟩
      rw [nextBest, ite_eq_right (not_or.mpr ⟨some, fun less => more
        ((order_lt_iff _ _).mpr less)⟩)]
      rv_fact

end BtcLean.Impl.ISA.RV64.Chain
