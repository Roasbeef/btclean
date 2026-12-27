import BtcLean.Impl.ISA.RV64.CoreShortHash.Program

/-!
  # A fresh SHA-1 or RIPEMD-160 object in Core on RV64

  The constructor stores the five initial words and a zero count.

  Checked claims:
  * `leads_construct`: afterwards the object holds the empty message. The
    function writes only to the object and to its frame.
-/

namespace BtcLean.Impl.ISA.RV64.CoreShortHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.ShortHash (Holds holds_initial)
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word}

set_option maxRecDepth 65536 in
/-- The constructor makes an object for the empty message. -/
theorem leads_construct (h : ShortHash) (prog : Program h p cell m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 32#64, 32))
    (ctx : Owned p.readable p.writable 8 (r 10, 96)) (gap : Apart (r 2 - 32#64, 32) (r 10, 96)) :
    Leads p lib ⟨Service.construct.base h, r, m⟩
      (Returned ⟨Service.construct.base h, r, m⟩ [(r 10, 96), (r 2 - 32#64, 32)] fun _ heap =>
        Holds h heap (r 10) []) := by
  have code := prog.methods .construct
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed⟩ :=
    (⟨prog.common.slot, prog.common.slotFixed, prog.common.slotValue, prog.common.guard,
      prog.common.guardFixed⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _)
  cases h <;>
  · simp only [image, Service.base, Service.code] at code ⊢
    rv_run code
    rv_run code
    rv_return
    refine holds_initial (fun i lt => ?_) (by simp only [readMemory]; rfl)
    interval_cases i <;> simp only [Tokenizer.word, readMemory] <;> rfl

end BtcLean.Impl.ISA.RV64.CoreShortHash
