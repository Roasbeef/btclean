import BtcLean.Impl.ISA.X86.Chain.ContextHeader.Cover
import BtcLean.Impl.ISA.X86.Chain.ContextHeader.Frame
import BtcLean.Impl.ISA.X86.Chain.ContextHeader.Site
import BtcLean.Impl.ISA.X86.Chain.Reached
import BtcLean.Impl.ISA.X86.Chain.Reject
import BtcLean.Impl.ISA.X86.Chain.StateInvalid

/-!
  # What the rejections of `ContextualCheckBlockHeader` have in common on x86-64

  Each of the five rejections builds a reason and a message on the stack. The
  message is always at the same place, and the reason at one of two places.

  Checked claims:
  * `Site.low`, `Site.high`, `Site.turned`, `Site.deep`: the places of the two
    strings.
  * `refused`: after both strings are returned the state is rejected and the
    frame is unchanged.
  * `leave`: the epilogue returns RAX.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain hiding Source Handed Reached reached
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P : HeaderChainParams}
  {fs a code : Word} {x last : BlockHeader} {rest : Branch} {m0 m heap : Memory}
  {r u w : Nat → Word} {g : Flags}

/-- The ranges that a rejection may change: the state and the stack below the saved
registers. -/
abbrev places (r : Nat → Word) : List (Word × Nat) := [(r 6, 72), (r 4 - 17208#64, 17144)]

/-- The state is rejected with the code `code`, and RAX is zero. The function
was entered with the memory `m0`, and the rejection began with the memory `m`. -/
abbrev Refused (p : Permissions) (fs : Word) (H : Heap (UserData p)) (r : Nat → Word)
    (m0 : Memory) (code : Word) (m : Memory) (v : Nat → Word) (heap : Memory) : Prop :=
  Frame p fs r m0 v heap ∧ v 0 = 0#64 ∧ Since H [] (places r) 10 m heap ∧
    RejectedState (user p) H (r 6) code m heap ∧ ShortState (r 6) heap

/-- A store of four bytes. -/
theorem stores (a : Word) {v : Word} : Changes [(a, 4)] m (storeLE 4 m a v) := by region

/-- A small number is read back. -/
theorem stored (a : Word) {v : Word} (small : (v.setWidth 32).setWidth 64 = v) :
    readLE (storeLE 4 m a v) a 4 = v := by
  x_fact
  rw [BitVec.ushiftRight_zero, small]

/-- The registers behind the calls of a rejection. -/
abbrev Rest (r w : Nat → Word) : Prop :=
  w 4 = r 4 - 808#64 ∧ w 5 = r 4 - 8#64 ∧ Forward w

/-- Prove the facts about the places of a rejection. -/
local macro "site_desk " site:ident : tactic => `(tactic|
  (have ⟨_, _, _, stack, taken, _, _, _, _, state, stateGap, _, _, _⟩ := $site
   have object : Owned (reads p) (writes p) 8 (r 6, 72) := state.object
   have low : r 4 - 808#64 - 4272#64 = r 4 - 5080#64 := by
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
       | exact taken_part taken (by region)
       | (change Owned (reads p) (writes p) _ _; region)))

set_option maxRecDepth 65536 in
/-- The places if the reason is at the lower address. The message is built first. -/
theorem Site.low (site : Site p H P a x last rest r m) :
    Desk (user p) H (places r) (r 4 - 808#64) (r 6) (r 4 - 440#64) (r 4 - 600#64) m := by
  site_desk site

set_option maxRecDepth 65536 in
/-- The places if the reason is at the higher address. The message is built first. -/
theorem Site.high (site : Site p H P a x last rest r m) :
    Desk (user p) H (places r) (r 4 - 808#64) (r 6) (r 4 - 440#64) (r 4 - 536#64) m := by
  site_desk site

set_option maxRecDepth 65536 in
/-- The places in the order in which `ValidationState::Invalid` takes the strings. -/
theorem Site.turned (site : Site p H P a x last rest r m) :
    Desk (user p) H (places r) (r 4 - 808#64) (r 6) (r 4 - 600#64) (r 4 - 440#64) m := by
  site_desk site

set_option maxRecDepth 65536 in
/-- The stack for a call of `ValidationState::Invalid`. -/
theorem Site.deep (site : Site p H P a x last rest r m) :
    Invalid.Deep p H (places r) (r 4 - 808#64) (r 6) (r 4 - 600#64) (r 4 - 440#64) m := by
  have ⟨_, _, _, stack, taken, _, _, _, _, _, stateGap, _, _, _⟩ := site
  have low : r 4 - 808#64 - 4288#64 = r 4 - 5096#64 := by
    rw [BitVec.sub_sub]
    rfl
  constructor <;> rw [low]
  case taken => exact taken_part taken (by region)
  case inside => exact ⟨_, .tail _ (.head _), by region⟩
  all_goals region

/-- Both strings are returned. -/
theorem refused {c : Nat} {v : Nat → Word} (host : Host p lib fs)
    (site : Site p H P a x last rest r m) (frame : Frame p fs r m0 u m)
    (keep : Frozen (user p) m heap)
    (done : Settled H (places r) (r 6) code c [] m heap) (few : c ≤ 10) (v0 : v 0 = 0#64)
    (now : Rest r v) : Refused p fs H r m0 code m v heap := by
  obtain ⟨since, rejected, short⟩ := done.finish
  have ⟨_, _, _, stack, taken, _, _, _, _, state, stateGap, _, _, _⟩ := site
  obtain ⟨v4, v5, forward⟩ := now
  obtain ⟨linked, _, _, _, link, s5, s15, s14, s13, s12, s3, sg⟩ := frame
  have slots := since.copy (taken_part (b := r 4 - 64#64) (k := 72) taken (by region)) (by
    simpa using ⟨by region, by region⟩)
  have cells := fixed_copy (p := user p) keep host.guardFixed
  have linked := linked.frozen keep
  refine ⟨?_, v0, since.less few, rejected, short⟩
  constructor <;> x_fact

set_option maxRecDepth 65536 in
/-- The epilogue returns RAX. -/
theorem leave {v : Word} {post : State → Prop} (host : Host p lib fs)
    (frame : Frame p fs r m0 u heap)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 17208#64, 17208))
    (top : Shown (reads p) 8 (r 4, 8))
    (link : Canonical (readLE m0 (r 4) 8)) (u0 : u 0 = v)
    (next : ∀ q f, q 0 = v → q 4 = r 4 + 8#64 → Keeps saved q r → Forward q →
      Leads p lib ⟨readLE m0 (r 4) 8, q, f, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockHeaderBase + 744#64, u, g, heap, fs⟩ post := by
  obtain ⟨linked, u4, u5, df, back, s5, s15, s14, s13, s12, s3, sg⟩ := frame
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := linked.header .contextualCheckBlockHeader
  x_run code'
  x_run code'
  refine next _ _ ?_ ?_ ?_ ?_
  · x_fact
  · x_fact
  · x_keeps
  · x_fact

end BtcLean.Impl.ISA.X86.Chain.ContextHeader
