import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.Cover
import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.Frame
import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.Site
import BtcLean.Impl.ISA.RV64.Chain.Reject

/-!
  # What the rejections of `ContextualCheckBlockHeader` have in common on RV64

  Each of the five rejections builds a reason and a message on the stack. The
  message is always at the same place, and the reason at one of two places.

  Checked claims:
  * `Site.low`, `Site.high`: the places of the two strings.
  * `refused`: after both strings are returned the state is rejected and the
    frame is unchanged.
  * `leave`: the epilogue returns register 8.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P : HeaderChainParams}
  {cell a code : Word} {x last : BlockHeader} {rest : Branch} {m heap : Memory}
  {r u w : Nat → Word}

/-- The ranges that a rejection may change: the state and the stack below the saved
registers. -/
abbrev places (r : Nat → Word) : List (Word × Nat) := [(r 11, 72), (r 2 - 17248#64, 17144)]

/-- The state is rejected with the code `code`, and register 8 is zero. -/
abbrev Refused (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r : Nat → Word) (code : Word) (m : Memory) (v : Nat → Word) (heap : Memory) : Prop :=
  Frame p lib cell r v heap ∧ v 8 = 0#64 ∧ Since H [] (places r) 10 m heap ∧
    RejectedState p H (r 11) code m heap ∧ ShortState (r 11) heap

/-- A store of four bytes. -/
theorem stores (a : Word) {v : Word} : Changes [(a, 4)] m (storeLE 4 m a v) := by region

/-- A small number is read back. -/
theorem stored (a : Word) {v : Word} (small : (v.setWidth 32).setWidth 64 = v) :
    readLE (storeLE 4 m a v) a 4 = v := by
  rv_fact
  rw [BitVec.ushiftRight_zero, small]

/-- The registers behind the calls of a rejection. -/
abbrev Rest (cell : Word) (r w : Nat → Word) : Prop :=
  w 2 = r 2 - 864#64 ∧ w 23 = cell ∧ Keeps [3, 4, 26, 27] w r

/-- Prove the facts about the places of a rejection. -/
local macro "site_desk " site:ident : tactic => `(tactic|
  (have ⟨_, stack, taken, _, _, _, _, state, stateGap, _⟩ := $site
   have object := state.object
   have low : r 2 - 864#64 - 4272#64 = r 2 - 5136#64 := by
     rw [BitVec.sub_sub]
     rfl
   constructor
   case stateIn => exact ⟨_, .head _, .refl⟩
   case stackIn => exact ⟨_, .tail _ (.head _), by rw [low]; region⟩
   case oneIn => exact ⟨_, .tail _ (.head _), by region⟩
   case twoIn => exact ⟨_, .tail _ (.head _), by region⟩
   all_goals
     try rw [low]
     first
       | region
       | exact state.taken
       | exact taken_part taken (by region)))

set_option maxRecDepth 65536 in
/-- The places if the reason is at the lower address. -/
theorem Site.low (site : Site p H P a x last rest r m) :
    Desk p H (places r) (r 2 - 864#64) (r 11) (r 2 - 632#64) (r 2 - 480#64) m := by
  site_desk site

set_option maxRecDepth 65536 in
/-- The places if the reason is at the higher address. -/
theorem Site.high (site : Site p H P a x last rest r m) :
    Desk p H (places r) (r 2 - 864#64) (r 11) (r 2 - 568#64) (r 2 - 480#64) m := by
  site_desk site

/-- Both strings are returned. -/
theorem refused {c : Nat} {v : Nat → Word} (site : Site p H P a x last rest r m)
    (frame : Frame p lib cell r u m) (keep : Frozen p m heap)
    (done : Recorded p H (places r) (r 11) code c [] m heap) (few : c ≤ 10) (v8 : v 8 = 0#64)
    (now : Rest cell r v) (host : Host p lib cell heap) (linked : HeaderCode p heap)
    (short : ShortState (r 11) heap) :
    Refused p lib H cell r code m v heap := by
  obtain ⟨since, rejected⟩ := done.finish
  have ⟨_, stack, taken, _, _, _, _, state, stateGap, _⟩ := site
  have object := state.object
  obtain ⟨v2, v23, kept⟩ := now
  obtain ⟨_, _, _, _, _, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, sg⟩ := frame
  have slots := since.copy (taken_part (b := r 2 - 104#64) (k := 104) taken (by region)) (by
    simpa using ⟨by region, by region⟩)
  have guardFixed := host.guardFixed
  have cells := fixed_copy (a := cell) (n := 8) keep guardFixed
  refine ⟨?_, v8, since.less few, rejected, short⟩
  constructor <;> rv_fact

set_option maxRecDepth 65536 in
/-- The epilogue returns register 8. -/
theorem leave {v : Word} {post : State → Prop} (frame : Frame p lib cell r u heap)
    (stack : Owned p.readable p.writable 16 (r 2 - 17248#64, 17248)) (u8 : u 8 = v)
    (next : ∀ q, q 10 = v → q 2 = r 2 → Keeps CoreSha.saved q r →
      Leads p lib ⟨r 1 &&& 18446744073709551614#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockHeaderBase + 536#64, u, heap⟩ post := by
  obtain ⟨host, code, u2, u23, kept, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, sg⟩ :=
    frame
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code.header .contextualCheckBlockHeader
  rv_run code'
  rv_run code'
  refine next _ ?_ ?_ ?_
  · rv_fact
  · rv_fact
  · rv_keeps

end BtcLean.Impl.ISA.RV64.Chain.ContextHeader
