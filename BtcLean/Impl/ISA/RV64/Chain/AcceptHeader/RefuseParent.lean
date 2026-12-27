import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Regs
import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.TellTwo

/-!
  # The rejections about the previous block in `AcceptBlockHeader` of Core on RV64

  Checked claims:
  * `refuse_missing`, `refuse_failed`, `refuse_branch`: with or without a message, the function
    returns false and the state is rejected.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {cell a c log : Word}
  {R : List (Word × Nat)} {d cost : Nat} {r u : Nat → Word} {m heap : Memory} {shows : Nat → Prop}

/-- Ask the log, write the message if it wants one, and reject the header. -/
local macro "refuse_parent " now:ident site:ident cover:ident all:ident verdict:ident
    fresh:ident regs:ident u18:ident u25:ident reject:ident tell:ident stop:num :
    tactic => `(tactic|
  (obtain ⟨u2, u24, kept, u9⟩ := $regs
   have u18 := $u18
   have u25 := $u25
   have now := $now
   have stack := Site.stack $site
   have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := now.frame.host
   have code' := now.frame.code.index .acceptBlockHeader
   rv_run code'
   rv_heap (now.tell .accept rfl $site $cover $all (by omega) ⟨by rv_fact, by rv_fact⟩)
     with q2 out2 same2 keeps2 ⟨next2, stay⟩
   have now := next2 same2
   have fresh := now.fresh $site $fresh stay
   have code' := now.frame.code.index .acceptBlockHeader
   rv_run code'
   refine leads_branch (fun _ => ?_) fun _ => ?_
   · rv_run code' $stop
     exact $reject (now.less (e := d + 16) (by omega)) $site $cover $all $verdict fresh
       (by omega) ⟨by rv_fact, by rv_fact, by rv_keeps, by rv_fact⟩ (by rv_fact) (by rv_fact)
   · refine from_there ($tell now $site $cover $all fresh (by omega)
       ⟨by rv_fact, by rv_fact, by rv_keeps, by rv_fact⟩ (by rv_fact) (by rv_fact)) ?_
     rintro v out ⟨regs, v19, v20, now, fresh⟩
     exact $reject (now.less (e := d + 16) (by omega)) $site $cover $all $verdict fresh
       (by omega) regs v19 v20))

set_option maxRecDepth 65536 in
/-- The previous header is not in the index. -/
theorem refuse_missing (now : Inside p lib H cell x R d [] r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 12, 72) ∈ R) (fresh : FreshState p H (r 12) heap)
    (few : d + 20 ≤ cost) (regs : Rejecting cell r u) (u18 : u 18 = r 2 - 216#64)
    (u25 : u 25 = r 11 + 4#64) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 1272#64, u, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64)
        (Refused p lib H cell R (d + 20) r 6#64 m)) := by
  refuse_parent now site cover all verdict fresh regs u18 u25 reject_missing tell_missing 1292

set_option maxRecDepth 65536 in
/-- The previous block failed. -/
theorem refuse_failed (now : Inside p lib H cell x R d [] r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 12, 72) ∈ R) (fresh : FreshState p H (r 12) heap)
    (few : d + 20 ≤ cost) (regs : Rejecting cell r u) (u18 : u 18 = r 2 - 216#64)
    (u25 : u 25 = r 11 + 4#64) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 1210#64, u, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64)
        (Refused p lib H cell R (d + 20) r 7#64 m)) := by
  refuse_parent now site cover all verdict fresh regs u18 u25 reject_failed tell_failed 1230

set_option maxRecDepth 65536 in
/-- A block before the previous block failed. -/
theorem refuse_branch (now : Inside p lib H cell x R d [] r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 12, 72) ∈ R) (fresh : FreshState p H (r 12) heap)
    (few : d + 20 ≤ cost) (regs : Rejecting cell r u) (u18 : u 18 = r 2 - 216#64)
    (u25 : u 25 = r 11 + 4#64) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 1146#64, u, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64)
        (Refused p lib H cell R (d + 20) r 7#64 m)) := by
  refuse_parent now site cover all verdict fresh regs u18 u25 reject_branch tell_branch 1168

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
