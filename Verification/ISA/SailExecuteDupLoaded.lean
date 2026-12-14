import SailExecuteDupText
import SailExecuteRAM

/-!
  # The joined RV64 stack helper image on the OP_DUP path

  The client calls DropN and DupN at their original addresses.
  Every conversion response protects the entire combined image.

  Checked claims:
  * The two helpers remain executable under the restriction to DupImages.
  * The joined fetch certificate applies to the live memory after NewEngine.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open EngineWitness (old live prior)
open PushFixture (ram)
open Execute (DropImages CheckImages)

set_option maxRecDepth 65536

variable {m heap : Memory}

/-- Both helper entry points retain executable access within
the single certified interval. -/
theorem dup_access (drop : DropImages ram live old m)
    (helper : NewEngine.Loaded live old m btcdRV64DupNBase btcdRV64DupN
      (TextAccess ram btcdRV64DupNBase btcdRV64DupN.size)) :
    DropImages (withinImages ram DupImages) live old m ∧
    NewEngine.Loaded live old m btcdRV64DupNBase btcdRV64DupN
      (TextAccess (withinImages ram DupImages) btcdRV64DupNBase btcdRV64DupN.size) := by
  have joined := combined dup_adjacent.1 drop.method.2.1 helper.2.1 drop.method.1 helper.1
  have all := (member_access (images := DupImages) .pair joined.1).2
  refine ⟨⟨⟨drop.method.1, ⟨drop.method.2.1.1, ?_⟩, drop.method.2.2⟩,
    ⟨drop.jump.1, member_access (.prior .jump (by decide)) drop.jump.2.1, drop.jump.2.2⟩,
    ⟨drop.convert.1, member_access (.prior .convert (by decide)) drop.convert.2.1,
      drop.convert.2.2⟩, drop.table⟩,
    helper.1, ⟨helper.2.1.1, ?_⟩, helper.2.2⟩
  · simpa using all.field 0 btcdRV64DropN.size (by decide +kernel)
  exact all.field 160 btcdRV64DupN.size (by decide +kernel)

/-- The restriction also keeps CheckErrorCondition, PopBool and NipN. -/
theorem dup_checks (h : CheckImages ram live old m) :
    CheckImages (withinImages ram DupImages) live old m :=
  ⟨⟨h.check.1, member_access (.prior .check (by decide)) h.check.2.1, h.check.2.2⟩,
    ⟨h.pop.1, member_access (.prior .pop (by decide)) h.pop.2.1, h.pop.2.2⟩,
    ⟨h.nip.1, member_access (.prior .nip (by decide)) h.nip.2.1, h.nip.2.2⟩⟩

/-- All images are mapped in the returned memory and covered by
the concrete responder's protected region. -/
theorem dup_loaded (text : ReturnText ram live old heap)
    (helper : NewEngine.Loaded live old m btcdRV64DupNBase btcdRV64DupN
      (TextAccess ram btcdRV64DupNBase btcdRV64DupN.size))
    (kept : Core.Heap.Preserved live old 296 m heap) :
    Loaded ram DupImages heap ∧ ∀ a code, DupImages a code → Span (prior 5) a code.size := by
  constructor
  · intro a code member
    cases member with
    | prior h => exact text.1 _ _ h
    | pair =>
      obtain ⟨access, drop, _⟩ := text.1 _ _ .drop
      obtain ⟨ex, mapped⟩ := combined dup_adjacent.1 access helper.2.1 drop (helper.after kept).1
      exact ⟨ex, mapped, _, dup_fetches⟩
  intro a code member
  cases member with
  | prior h =>
    exact text.2 (prior 5) (fun _ _ span _ => span.mono EngineWitness.dropLive.original) _ _ h
  | pair => exact EngineWitness.priorSpan (by decide +kernel)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.dup_access
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.dup_checks
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.dup_loaded

end BtcLean.Impl.ISA.RV64.SailCheck
