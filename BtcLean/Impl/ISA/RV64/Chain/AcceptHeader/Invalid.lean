import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Refused

/-!
  # The rejections of `AcceptBlockHeader` in Core on RV64

  Three checks of the function itself use `BlockValidationState::Invalid`. The message is
  always empty. The compiler made one copy of the code for each check, and two copies for the
  previous block that failed.

  Checked claims:
  * `reject_known`: the block of the header failed before, with `BLOCK_CACHED_INVALID`.
  * `reject_missing`: the previous header is not in the index, with `BLOCK_MISSING_PREV`.
  * `reject_failed`, `reject_branch`: a previous block failed, with `BLOCK_INVALID_PREV`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {cell a c log : Word}
  {R : List (Word × Nat)} {d cost : Nat} {r w : Nat → Word} {m heap : Memory} {shows : Nat → Prop}

/-- The places of a rejection. -/
theorem Site.desk (site : Site p p lib H P genesis I x cell a c cost r m) (all : stackOf r ∈ R)
    (verdict : (r 12, 72) ∈ R) :
    Desk p H R (r 2 - 544#64) (r 12) (r 2 - 184#64) (r 2 - 152#64) m := by
  have stack := site.stack
  have state := site.state.object
  have gap := site.stateGap
  have low : r 2 - 544#64 - 4272#64 = r 2 - 4816#64 := by
    rw [BitVec.sub_sub]
    rfl
  constructor
  case stateIn => exact ⟨_, verdict, .refl⟩
  case stackIn => exact ⟨_, all, by rw [low]; region⟩
  case oneIn => exact ⟨_, all, by region⟩
  case twoIn => exact ⟨_, all, by region⟩
  all_goals
    try rw [low]
    first
      | region
      | exact site.state.taken
      | exact taken_part site.stackTaken (by region)

/-- The registers in front of a rejection. -/
def Rejecting (cell : Word) (r u : Nat → Word) : Prop :=
  u 2 = r 2 - 544#64 ∧ u 24 = cell ∧ Keeps [3, 4] u r ∧ u 9 = r 12

/-- Run a copy of the code. The reason `one` has `n` bytes. -/
local macro "reject " now:ident site:ident cover:ident all:ident verdict:ident fresh:ident
    regs:ident one:ident code:term:max
    linked:ident last:tactic : tactic => `(tactic|
  (obtain ⟨w2, w24, kept, w9⟩ := $regs
   have now := $now
   have stack := Site.stack $site
   have fresh := $fresh
   have desk := Site.desk $site $all $verdict
   have low : r 2 - 544#64 - 4272#64 = r 2 - 4816#64 := by
     rw [BitVec.sub_sub]
     rfl
   have stack' := desk.stack
   have stateGap := Site.stateGap $site
   have state := desk.state
   have empty := now.frame.code.empty.text 0 0 (by decide) (b := 0xae12e8#64) rfl (by decide)
     (by decide)
   have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := now.frame.host
   have code' := now.frame.code.index .acceptBlockHeader
   rv_run code'
   rv_heap (desk.reason (cell := cell) now.texts now.frame.host now.frame.code.checks.text
     (Cover.header $cover).heaps (Cover.header $cover).texts $one (by decide)
     (now.room $site 1 (by omega))) with q out same keeps ⟨step, y, y1, ys, texts⟩
   rw [below, low] at step
   have now := now.step $site step same (by simp) (by
     simpa using ⟨⟨by region, by region⟩, by region, by region⟩) texts
     (by simpa using .inl y1)
   have fresh := fresh.since step (by simpa using ⟨by region, by region⟩)
   have code' := now.frame.code.index .acceptBlockHeader
   rv_run code'
   rv_heap (desk.message (cell := cell) now.texts y1 now.frame.host now.frame.code.checks.text
     (Cover.header $cover).heaps (Cover.header $cover).texts empty (by decide)
     (now.room $site 1 (by omega))) with q2 out2 same2 keeps2 ⟨step2, z, z1, zs, texts⟩
   rw [below, low] at step2
   have now := now.step $site step2 same2 (by simp) (by
     simpa using ⟨⟨by region, by region⟩, by region, by region⟩) texts
     (by simpa [y1] using ⟨.inr (.inl z1), .inl rfl⟩)
   have fresh := fresh.since step2 (by simpa using ⟨by region, by region⟩)
   have code' := now.frame.code.index .acceptBlockHeader
   rv_run code'
   rv_heap (desk.invalid (cell := cell) (code := $code) .block now.texts y1 z1 (by omega) fresh
     now.frame.host now.frame.code.checks.text (Cover.header $cover).heaps
     (now.room $site 2 (by omega)) (few := by decide)) with q3 out3 same3 keeps3
     ⟨q10, ⟨step3, _⟩, mode, result, u, v, u1, v1, texts⟩
   rw [below, low] at step3
   have now := now.step $site step3 same3 (by simp) (by
     simpa using ⟨⟨by region, by region⟩, by region, by region⟩) texts (by
     simpa [y1, z1, u1, v1] using ⟨.inr (.inr (.inr rfl)), .inr (.inr (.inl rfl)),
       .inr (.inl rfl), .inl rfl⟩)
   have $linked:ident := now.frame.code.index .acceptBlockHeader
   $last
   exact refuse_second (us := [v, u]) (vs := []) now $site $cover $all rfl z1 y1 u1 v1 mode result
     ⟨by rv_fact, by rv_fact, by rv_keeps, by rv_fact, by rv_fact⟩ (by rv_fact)))

set_option maxRecDepth 65536 in
/-- The block of the header failed before. -/
theorem reject_known (now : Inside p lib H cell x R d [] r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 12, 72) ∈ R) (fresh : FreshState p H (r 12) heap)
    (few : d + 4 ≤ cost) (regs : Rejecting cell r w) (w19 : w 19 = r 2 - 152#64) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 604#64, w, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64)
        (Refused p lib H cell R (d + 4) r 3#64 m)) := by
  have one := now.frame.code.duplicate.text 0 9 (by decide) (b := 0x9ae498#64) rfl (by decide)
    (by decide)
  reject now site cover all verdict fresh regs one 3#64 code' (clear code')

set_option maxRecDepth 65536 in
/-- The previous header is not in the index. -/
theorem reject_missing (now : Inside p lib H cell x R d [] r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 12, 72) ∈ R) (fresh : FreshState p H (r 12) heap)
    (few : d + 4 ≤ cost) (regs : Rejecting cell r w) (w19 : w 19 = r 2 - 152#64)
    (w20 : w 20 = r 2 - 184#64) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 1292#64, w, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64)
        (Refused p lib H cell R (d + 4) r 6#64 m)) := by
  have one := now.frame.code.texts.text 120 18 (by decide) (b := 0x939b20#64) rfl (by decide)
    (by decide)
  reject now site cover all verdict fresh regs one 6#64 code' (rv_run code' 648)

set_option maxRecDepth 65536 in
/-- The previous block failed. -/
theorem reject_failed (now : Inside p lib H cell x R d [] r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 12, 72) ∈ R) (fresh : FreshState p H (r 12) heap)
    (few : d + 4 ≤ cost) (regs : Rejecting cell r w) (w19 : w 19 = r 2 - 152#64)
    (w20 : w 20 = r 2 - 184#64) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 1230#64, w, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64)
        (Refused p lib H cell R (d + 4) r 7#64 m)) := by
  have one := now.frame.code.texts.text 184 11 (by decide) (b := 0x939b60#64) rfl (by decide)
    (by decide)
  reject now site cover all verdict fresh regs one 7#64 code' (rv_run code' 648)

set_option maxRecDepth 65536 in
/-- A block before the previous block failed. -/
theorem reject_branch (now : Inside p lib H cell x R d [] r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 12, 72) ∈ R) (fresh : FreshState p H (r 12) heap)
    (few : d + 4 ≤ cost) (regs : Rejecting cell r w) (w19 : w 19 = r 2 - 152#64)
    (w20 : w 20 = r 2 - 184#64) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 1168#64, w, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64)
        (Refused p lib H cell R (d + 4) r 7#64 m)) := by
  have one := now.frame.code.texts.text 184 11 (by decide) (b := 0x939b60#64) rfl (by decide)
    (by decide)
  reject now site cover all verdict fresh regs one 7#64 code' (rv_run code' 648)

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
