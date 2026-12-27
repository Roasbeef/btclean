import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.AskLog
import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.JudgedPrint

/-!
  # The end of a failed check in `AcceptBlockHeader` of Core on RV64

  Checked claims:
  * `judged_first`, `judged_second`: with or without a message, the function returns false and
    the state is rejected.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {cell a c log code : Word}
  {R : List (Word × Nat)} {d cost : Nat} {s v : Text} {r u : Nat → Word} {m heap : Memory}
  {shows : Nat → Prop}

set_option maxRecDepth 65536 in
/-- The function returns false without a message. -/
private theorem judged_quiet (h : Judged p lib H cell x R d [] r code s v m heap)
    (u2 : u 2 = r 2 - 544#64) (u24 : u 24 = cell) (kept : Keeps [3, 4] u r) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 338#64, u, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64) (Refused p lib H cell R d r code m)) := by
  have code' := h.now.frame.code.index .acceptBlockHeader
  rv_run code' 152
  exact reached ⟨⟨by rv_fact, by rv_fact, by rv_keeps, by rv_fact⟩, h.now.frame, h.now.same,
    h.now.texts.step, h.now.texts.rejected h.one h.two h.mode h.result⟩

set_option maxRecDepth 65536 in
/-- `CheckBlockHeader` has failed. -/
theorem judged_first (h : Judged p lib H cell x R d [] r code s v m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (few : d + 20 ≤ cost) (regs : Regs cell c r u) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 688#64, u, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64)
        (Refused p lib H cell R (d + 20) r code m)) := by
  obtain ⟨u2, u8, u9, u18, u21, u22, u23, u24, kept⟩ := regs
  have stack := site.stack
  have now := h.now
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := now.frame.host
  have code' := now.frame.code.index .acceptBlockHeader
  ask_log now site cover all code' out2 stay
  have h := h.next (vs := []) site now stay
  rv_run code'
  refine leads_branch (fun _ => ?_) fun _ => ?_
  · refine (judged_quiet h (by rv_fact) (by rv_fact) (by rv_keeps)).mono ?_
    rintro s ⟨pc, regs, frame, same, step, rejected⟩
    exact ⟨pc, regs, frame, same, step.less (by omega), rejected⟩
  · refine (print_first h site cover all (by omega) ⟨by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩).mono ?_
    rintro s ⟨pc, regs, frame, same, step, rejected⟩
    exact ⟨pc, regs, frame, same, step.less (by omega), rejected⟩

set_option maxRecDepth 65536 in
/-- `ContextualCheckBlockHeader` has failed. -/
theorem judged_second (h : Judged p lib H cell x R d [] r code s v m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (few : d + 20 ≤ cost) (regs : Regs cell c r u) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 1570#64, u, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64)
        (Refused p lib H cell R (d + 20) r code m)) := by
  obtain ⟨u2, u8, u9, u18, u21, u22, u23, u24, kept⟩ := regs
  have stack := site.stack
  have now := h.now
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := now.frame.host
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code'
  rv_heap (now.tell .accept rfl site cover all (by omega) ⟨by rv_fact, by rv_fact⟩)
    with q2 out2 same2 keeps2 ⟨next2, stay⟩
  have now := next2 same2
  have code' := now.frame.code.index .acceptBlockHeader
  have h := h.next (vs := []) site now stay
  rv_run code'
  refine leads_branch (fun _ => ?_) fun _ => ?_
  · refine (judged_quiet h (by rv_fact) (by rv_fact) (by rv_keeps)).mono ?_
    rintro s ⟨pc, regs, frame, same, step, rejected⟩
    exact ⟨pc, regs, frame, same, step.less (by omega), rejected⟩
  · refine (print_second h site cover all (by omega) ⟨by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩).mono ?_
    rintro s ⟨pc, regs, frame, same, step, rejected⟩
    exact ⟨pc, regs, frame, same, step.less (by omega), rejected⟩

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
