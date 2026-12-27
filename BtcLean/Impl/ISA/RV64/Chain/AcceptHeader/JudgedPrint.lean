import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Judged
import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Refused
import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Regs

/-!
  # The message after a failed check in `AcceptBlockHeader` of Core on RV64

  The function prints the block hash and the state into two strings and writes them into the
  log. The code has this part twice, once for `CheckBlockHeader` and once for
  `ContextualCheckBlockHeader`.

  Checked claims:
  * `print_first`, `print_second`: the function returns false and the state is rejected.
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

/-- Write the message. The names of the function and of the file are at `k1` to `k4`. -/
local macro "print_state " h:ident site:ident cover:ident all:ident linked:ident out:ident
    k1:term:max k2:term:max k3:term:max k4:term:max format:term:max : tactic => `(tactic|
  (rv_run $linked
   refine leads_pause (known := fun heap => Changes [spare r] $out heap ∧
     readLE heap (r 2 - $k1) 8 = 17#64 ∧ readLE heap (r 2 - $k2) 8 = 0x937950#64 ∧
     readLE heap (r 2 - $k3) 8 = 14#64 ∧ readLE heap (r 2 - $k4) 8 = 0x936ab0#64)
     ⟨by region, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩ ?_
   rintro heap3 ⟨stores, l1, l2, l3, l4⟩
   obtain ⟨_, now, stay⟩ := (Judged.now $h).args $site $all stores
   have $h := ($h).next (vs := []) $site now stay
   rv_heap (now.hashText $site $cover $all (by omega) (.inl rfl) (by
     simpa using Judged.off $h $site (by region)) (a := r 2 - 216#64) (by region)
     (w11 := by rv_fact)) with q3 out3 same3 keeps3 ⟨stay3, keep3, z, z1, small, next⟩
   have now := next same3
   have $h := ($h).next (vs := [z]) $site now stay3
   have $linked := now.frame.code.index .acceptBlockHeader
   rv_run $linked
   rv_heap (now.print .state rfl $site $cover $all (by omega) (.inr rfl) (by
     simpa [z1] using Judged.off $h $site (b := r 2 - 152#64) (by region))
     (Judged.arguments $h $site (by rv_fact)))
     with q4 out4 same4 keeps4 ⟨stay4, keep4, y, y1, small', next4⟩
   have now := next4 same4
   have $h := ($h).next (vs := [y, z]) $site now stay4
   have $linked := now.frame.code.index .acceptBlockHeader
   rv_run $linked
   rv_heap (now.tellThree $site $cover $all (by omega) (.tail _ (.head _)) (.head _) small small'
     z1 y1 ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩ $format (by rv_fact) (by rv_fact))
     with q5 out5 same5 keeps5 ⟨next5, stay5⟩
   have now := next5 same5
   have $h := ($h).next (vs := [y, z]) $site now stay5
   have $linked := now.frame.code.index .acceptBlockHeader
   rv_run $linked 318
   exact refuse_first (us := []) (vs := [v, s]) (now.less (by omega)) $site $cover $all rfl y1 z1
     (Judged.one $h) (Judged.two $h) (Judged.mode $h) (Judged.result $h)
     ⟨by rv_fact, by rv_fact, by rv_keeps, by rv_fact, by rv_fact⟩))

set_option maxRecDepth 65536 in
/-- The message after `CheckBlockHeader`. -/
theorem print_first (h : Judged p lib H cell x R d [] r code s v m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (few : d + 12 ≤ cost) (regs : Regs cell c r u) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 714#64, u, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64)
        (Refused p lib H cell R (d + 12) r code m)) := by
  obtain ⟨u2, u8, u9, u18, u21, u22, u23, u24, kept⟩ := regs
  have stack := site.stack
  have now := h.now
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := now.frame.host
  have code' := now.frame.code.index .acceptBlockHeader
  print_state h site cover all code' heap 488#64 480#64 472#64 464#64 (.inl (by rv_fact))

set_option maxRecDepth 65536 in
/-- The message after `ContextualCheckBlockHeader`. -/
theorem print_second (h : Judged p lib H cell x R d [] r code s v m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (few : d + 12 ≤ cost) (regs : Regs cell c r u) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 1584#64, u, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64)
        (Refused p lib H cell R (d + 12) r code m)) := by
  obtain ⟨u2, u8, u9, u18, u21, u22, u23, u24, kept⟩ := regs
  have stack := site.stack
  have now := h.now
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := now.frame.host
  have code' := now.frame.code.index .acceptBlockHeader
  print_state h site cover all code' heap 392#64 384#64 376#64 368#64 (.inr (by rv_fact))

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
