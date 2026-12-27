import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.AskLog
import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Invalid

/-!
  # The messages about the previous block in `AcceptBlockHeader` of Core on RV64

  If the previous block is not known or has failed, the function prints the block hash and the
  hash of the previous block. The code has this part three times.

  Checked claims:
  * `tell_missing`, `tell_failed`, `tell_branch`: the message changes neither the state nor the
    frame.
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

/-- The registers and the memory behind a message. The state is still fresh. -/
def Told (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word) (x : BlockHeader)
    (R : List (Word × Nat)) (d : Nat) (r : Nat → Word) (m : Memory) (v : Nat → Word)
    (out : Memory) : Prop :=
  Rejecting cell r v ∧ v 19 = r 2 - 152#64 ∧ v 20 = r 2 - 184#64 ∧
    Inside p lib H cell x R d [] r m out ∧ FreshState p H (r 12) out

/-- Write the message. The names of the function and of the file are at `k1` to `k4`. -/
local macro "tell_two " now:ident site:ident cover:ident all:ident fresh:ident regs:ident
    u18:ident u25:ident k1:term:max k2:term:max k3:term:max k4:term:max format:term:max
    stop:num : tactic => `(tactic|
  (obtain ⟨u2, u24, kept, u9⟩ := $regs
   have u18 := $u18
   have u25 := $u25
   have stack := Site.stack $site
   have now := $now
   have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := now.frame.host
   have code' := now.frame.code.index .acceptBlockHeader
   have object := (Site.header $site).object.1
   rv_run code'
   refine leads_pause (known := fun out => Changes [spare r] heap out ∧
     readLE out (r 2 - $k1) 8 = 17#64 ∧ readLE out (r 2 - $k2) 8 = 0x937950#64 ∧
     readLE out (r 2 - $k3) 8 = 14#64 ∧ readLE out (r 2 - $k4) 8 = 0x936ab0#64)
     ⟨by region, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩ ?_
   rintro heap3 ⟨stores, l1, l2, l3, l4⟩
   obtain ⟨_, now, stay⟩ := now.args $site $all stores
   have fresh := now.fresh $site $fresh stay
   rv_heap (now.hashText $site $cover $all (by omega) (.inl rfl) (by simp) (a := r 2 - 216#64)
     (by region) (w11 := by rv_fact)) with q3 out3 same3 keeps3
     ⟨stay3, keep3, z, z1, small, next⟩
   have now := next same3
   have fresh := now.fresh $site fresh stay3
   have code' := now.frame.code.index .acceptBlockHeader
   rv_run code'
   rv_heap (now.hashText $site $cover $all (by omega) (.inr rfl) (by simp [z1])
     (a := r 11 + 4#64) (by region) (w11 := by rv_fact)) with q4 out4 same4 keeps4
     ⟨stay4, keep4, y, y1, small', next4⟩
   have now := next4 same4
   have fresh := now.fresh $site fresh stay4
   have code' := now.frame.code.index .acceptBlockHeader
   rv_run code'
   refine leads_pause (known := fun out => Changes [spare r] out4 out ∧
     readLE out (r 2 - 544#64) 8 = r 2 - 184#64 ∧ readLE out (r 2 - 536#64) 8 = r 2 - 152#64)
     ⟨by region, by rv_fact, by rv_fact⟩ ?_
   rintro heap5 ⟨stores, l1, l2⟩
   obtain ⟨_, now, stay⟩ := now.args $site $all stores
   have fresh := now.fresh $site fresh stay
   rv_heap (now.tellTwo $site $cover $all (by omega) (.tail _ (.head _)) (.head _) small small'
     z1 y1 ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩ $format l1 l2)
     with q5 out5 same5 keeps5 ⟨next5, stay5⟩
   have now := next5 same5
   have fresh := now.fresh $site fresh stay5
   have code' := now.frame.code.index .acceptBlockHeader
   rv_run code'
   rv_heap (now.drop (us := []) $site $cover $all y1) with q6 out6 same6 keeps6 ⟨next6, stay6⟩
   have now := next6 same6
   have fresh := now.fresh $site fresh stay6
   have code' := now.frame.code.index .acceptBlockHeader
   rv_run code'
   rv_heap (now.drop (us := []) $site $cover $all z1) with q7 out7 same7 keeps7 ⟨next7, stay7⟩
   have now := next7 same7
   have fresh := now.fresh $site fresh stay7
   have code' := now.frame.code.index .acceptBlockHeader
   rv_run code' $stop
   exact reached ⟨⟨by rv_fact, by rv_fact, by rv_keeps, by rv_fact⟩, by rv_fact, by rv_fact,
     now.less (by omega), fresh⟩))

set_option maxRecDepth 65536 in
/-- The previous header is not in the index. -/
theorem tell_missing (now : Inside p lib H cell x R d [] r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (fresh : FreshState p H (r 12) heap) (few : d + 12 ≤ cost)
    (regs : Rejecting cell r u) (u18 : u 18 = r 2 - 216#64) (u25 : u 25 = r 11 + 4#64) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 1452#64, u, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 1292#64)
        (Told p lib H cell x R (d + 12) r m)) := by
  tell_two now site cover all fresh regs u18 u25 456#64 448#64 440#64 432#64
    (.inl (by rv_fact)) 1292

set_option maxRecDepth 65536 in
/-- The previous block failed. -/
theorem tell_failed (now : Inside p lib H cell x R d [] r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (fresh : FreshState p H (r 12) heap) (few : d + 12 ≤ cost)
    (regs : Rejecting cell r u) (u18 : u 18 = r 2 - 216#64) (u25 : u 25 = r 11 + 4#64) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 1334#64, u, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 1230#64)
        (Told p lib H cell x R (d + 12) r m)) := by
  tell_two now site cover all fresh regs u18 u25 424#64 416#64 408#64 400#64
    (.inr (by rv_fact)) 1230

set_option maxRecDepth 65536 in
/-- A block before the previous block failed. -/
theorem tell_branch (now : Inside p lib H cell x R d [] r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (fresh : FreshState p H (r 12) heap) (few : d + 12 ≤ cost)
    (regs : Rejecting cell r u) (u18 : u 18 = r 2 - 216#64) (u25 : u 25 = r 11 + 4#64) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 1676#64, u, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 1168#64)
        (Told p lib H cell x R (d + 12) r m)) := by
  tell_two now site cover all fresh regs u18 u25 344#64 336#64 328#64 320#64
    (.inr (by rv_fact)) 1168

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
