import BtcLean.Impl.ISA.RV64.Chain.InputSigOps.Finish
import BtcLean.Impl.ISA.RV64.Chain.InputSigOps.Two
import BtcLean.Impl.ISA.RV64.Chain.MallocCalls
import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes

/-!
# The cleanup of Core's witness count for an input

The machine code has two copies of the cleanup: one for a last push that is a
witness program and one for any other push.

Checked claims:

* `inputScript`, `inputData`: the cleanup with a count.
* `inputDropped`, `inputZero`: the cleanup without a program. The count is 0.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u : Nat → Word}
  {b b' cell d s x : Word} {c c' n spent : Nat} {data program : List UInt8}
  {m heap out : Memory}

set_option maxRecDepth 65536 in
/-- The function has a count and frees the script. -/
theorem inputScript (cover : lib.Covers (heapLibrary H))
    (stack : Owned p.readable p.writable 16 (r 2 - 4416#64, 4416)) (small : data.length < 2 ^ 30)
    (u10 : u 10 = x) (now : InputHeld p lib H cell r m spent program data b' c' b c d u heap) :
    Leads p lib ⟨coreRV64CountWitnessSigOpsBase + 446#64, u, heap⟩
      (Reached (coreRV64CountWitnessSigOpsBase + 456#64) fun q out => q 8 = x ∧
        InputTwo p lib H cell r m spent program data b' c' b c q out) := by
  obtain ⟨u2, u18, kept, saved, held, pushed, fresh, place, size, offData, offBlock, offPlace⟩ :=
    id now
  have code' := saved.code .countWitnessSigOps
  rcases place.place with ⟨short, _⟩ | ⟨long, valid, ptr, live, _⟩
  · rw [ite_eq_left short] at size
    rv_run code' 456 528
    rw [sext_word (by omega), toNat_small (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    exact reached ⟨by rv_fact, now.two (by rv_fact) (by rv_fact) (by rv_keeps)⟩
  · rw [ite_eq_right (by omega)] at size
    rv_run code' 456 528
    rw [sext_word (by omega), toNat_small (by omega)]
    refine leads_branch (fun _ => ?_) fun no => absurd (by omega) no
    have host := saved.host
    obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
    rv_run code' 456
    replace now := fun _ : Unit => now
    clear held pushed
    rv_heap (leads_free (n := data.length) cover) with w fin same keeps _
    have release : H.Release [(r 2 - 208#64 - 4096#64, 4096)] heap fin d data.length := by
      assumption
    rw [show r 2 - 208#64 - 4096#64 = r 2 - 4304#64 by rw [BitVec.sub_sub]; rfl] at release
    have two := (now ()).freed long release (by assumption) (q := w) (by rv_fact) (by rv_fact)
      (by rv_keeps)
    have code' := two.saved.code .countWitnessSigOps
    rv_run code' 456
    exact reached ⟨by rv_fact, two⟩

set_option maxRecDepth 65536 in
/-- The function has no program and frees the script. -/
theorem inputDropped (cover : lib.Covers (heapLibrary H))
    (stack : Owned p.readable p.writable 16 (r 2 - 4416#64, 4416)) (small : data.length < 2 ^ 30)
    (now : InputHeld p lib H cell r m spent program data b' c' b c d u heap) :
    Leads p lib ⟨coreRV64CountWitnessSigOpsBase + 498#64, u, heap⟩
      (Reached (coreRV64CountWitnessSigOpsBase + 506#64) fun q out =>
        InputTwo p lib H cell r m spent program data b' c' b c q out) := by
  obtain ⟨u2, u18, kept, saved, held, pushed, fresh, place, size, offData, offBlock, offPlace⟩ :=
    id now
  have code' := saved.code .countWitnessSigOps
  rcases place.place with ⟨short, _⟩ | ⟨long, valid, ptr, live, _⟩
  · rw [ite_eq_left short] at size
    rv_run code' 506 540
    rw [sext_word (by omega), toNat_small (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    exact reached (now.two (by rv_fact) (by rv_fact) (by rv_keeps))
  · rw [ite_eq_right (by omega)] at size
    rv_run code' 506 540
    rw [sext_word (by omega), toNat_small (by omega)]
    refine leads_branch (fun _ => ?_) fun no => absurd (by omega) no
    have host := saved.host
    obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
    rv_run code' 506
    replace now := fun _ : Unit => now
    clear held pushed
    rv_heap (leads_free (n := data.length) cover) with w fin same keeps _
    have release : H.Release [(r 2 - 208#64 - 4096#64, 4096)] heap fin d data.length := by
      assumption
    rw [show r 2 - 208#64 - 4096#64 = r 2 - 4304#64 by rw [BitVec.sub_sub]; rfl] at release
    have two := (now ()).freed long release (by assumption) (q := w) (by rv_fact) (by rv_fact)
      (by rv_keeps)
    have code' := two.saved.code .countWitnessSigOps
    rv_run code' 506
    exact reached two

set_option maxRecDepth 65536 in
/-- The function has a count and frees the pushed data. -/
theorem inputData (cover : lib.Covers (heapLibrary H))
    (stack : Owned p.readable p.writable 16 (r 2 - 4416#64, 4416))
    (taken : H.Owned m (r 2 - 4416#64) 4416)
    (u8 : u 8 = BitVec.ofNat 64 (n % 2 ^ 32))
    (now : InputTwo p lib H cell r m spent program data b' c' b c u heap) :
    Leads p lib ⟨coreRV64CountWitnessSigOpsBase + 456#64, u, heap⟩
      (InputCounted p lib H cell r m n spent) := by
  obtain ⟨u2, u18, kept, saved, held, pushed, fresh, offBlock⟩ := id now
  have first := pushed.first
  have edge := pushed.edge
  have code' := saved.code .countWitnessSigOps
  have heldAt := fun _ : Unit => held
  replace now := fun _ : Unit => now
  clear held
  rv_run code' 122 188
  refine leads_branch (fun null => ?_) fun some => ?_
  · exact .done ⟨rfl, by rv_fact, by rv_fact, by rv_fact, by dsimp only; rv_keeps, saved,
      _, _, _, heldAt ()⟩
  · obtain ⟨_, zero⟩ | ⟨pos, nonzero, live⟩ := pushed.live
    · exact absurd zero some
    rv_run code' 122
    rw [add_sub_cancel_word]
    have host := saved.host
    obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
    have limit : c < 2 ^ 64 := pushed.small.trans_lt (by decide)
    clear first edge
    replace pushed := fun _ : Unit => pushed
    rv_heap (leads_delete (n := c) cover) with w fin same keeps _
    have release : H.Release [(r 2 - 208#64 - 4096#64, 4096)] heap fin b c := by assumption
    rw [show r 2 - 208#64 - 4096#64 = r 2 - 4304#64 by rw [BitVec.sub_sub]; rfl] at release
    obtain ⟨saved, held⟩ := (now ()).freed taken pos release (by assumption)
    have code' := saved.code .countWitnessSigOps
    rv_run code' 122
    exact .done ⟨rfl, by rv_fact, by rv_fact, by rv_fact, by dsimp only; rv_keeps, saved, _, _, _,
      held⟩

set_option maxRecDepth 65536 in
/-- The function has no program and frees the pushed data. -/
theorem inputZero (cover : lib.Covers (heapLibrary H))
    (stack : Owned p.readable p.writable 16 (r 2 - 4416#64, 4416))
    (taken : H.Owned m (r 2 - 4416#64) 4416)
    (now : InputTwo p lib H cell r m spent program data b' c' b c u heap) :
    Leads p lib ⟨coreRV64CountWitnessSigOpsBase + 506#64, u, heap⟩
      (InputCounted p lib H cell r m 0 spent) := by
  obtain ⟨u2, u18, kept, saved, held, pushed, fresh, offBlock⟩ := id now
  have first := pushed.first
  have edge := pushed.edge
  have code' := saved.code .countWitnessSigOps
  have heldAt := fun _ : Unit => held
  replace now := fun _ : Unit => now
  clear held
  rv_run code' 122 188
  refine leads_branch (fun null => ?_) fun some => ?_
  · rv_run code' 122
    exact .done ⟨rfl, by rv_fact, by rv_fact, by rv_fact; rfl, by dsimp only; rv_keeps, saved,
      _, _, _, heldAt ()⟩
  · obtain ⟨_, zero⟩ | ⟨pos, nonzero, live⟩ := pushed.live
    · exact absurd zero some
    rv_run code' 122
    rw [add_sub_cancel_word]
    have host := saved.host
    obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
    have limit : c < 2 ^ 64 := pushed.small.trans_lt (by decide)
    clear first edge
    replace pushed := fun _ : Unit => pushed
    rv_heap (leads_delete (n := c) cover) with w fin same keeps _
    have release : H.Release [(r 2 - 208#64 - 4096#64, 4096)] heap fin b c := by assumption
    rw [show r 2 - 208#64 - 4096#64 = r 2 - 4304#64 by rw [BitVec.sub_sub]; rfl] at release
    obtain ⟨saved, held⟩ := (now ()).freed taken pos release (by assumption)
    have code' := saved.code .countWitnessSigOps
    rv_run code' 122
    exact .done ⟨rfl, by rv_fact, by rv_fact, by rv_fact; rfl, by dsimp only; rv_keeps, saved, _, _,
      _, held⟩

end BtcLean.Impl.ISA.RV64.Chain
