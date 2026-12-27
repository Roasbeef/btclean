import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.RejectEnd

/-!
  # The rejections for the time of a header in Core on RV64

  Checked claims:
  * `leads_rejectOld`, `leads_rejectWarp`: the state records
    `BLOCK_INVALID_HEADER`.
  * `leads_rejectNew`: the state records `BLOCK_TIME_FUTURE`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P : HeaderChainParams}
  {cell a code : Word} {x last : BlockHeader} {rest : Branch} {m heap : Memory}
  {r u w : Nat → Word} {shows : Nat → Prop} {y z : Text} {c : Nat}

/-- Run one of the two rejections that store the result code themselves. The texts
have `n` and `k` bytes at the offsets `i` and `j`. The step `last` leads to the code
that both share. -/
local macro "reject_inline " cover:ident site:ident frame:ident room:ident
    linked:ident code:term:max b1:term:max b2:term:max i:num n:num j:num k:num last:tactic :
    tactic => `(tactic|
  (have start : Texts p H (places r) 0 [] m m := .start .refl
   have desk := Site.low $site
   have fresh := Site.state $site
   have texts := Site.texts $site
   have room : ∃ k, H.room m (k + 4) := ($room).imp fun k all => room_fewer (n := 6) all
   obtain ⟨host, ready, u2, u23, kept, _⟩ := id $frame
   have one := texts.text $i $n (by decide) (b := $b1) rfl (by decide) (by decide)
   have two := texts.text $j $k (by decide) (b := $b2) rfl (by decide) (by decide)
   have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
   have state := desk.state
   have later : Later p m m := .refl
   have code' := ready.header .contextualCheckBlockHeader
   rv_run code'
   rv_heap (desk.reason (cell := cell) start host ready.text (Cover.heaps $cover)
     (Cover.texts $cover) one (by decide) (start.room room 1 (by decide)))
     with q out same keeps ⟨step, x, x1, xs, now⟩
   have fresh := fresh.since step (by simpa using ⟨desk.stateOne.symm, desk.stateGap⟩)
   have code' := ready.header .contextualCheckBlockHeader
   rv_run code'
   rv_heap (desk.message (cell := cell) now x1 host ready.text (Cover.heaps $cover)
     (Cover.texts $cover) two (by decide) (now.room room 1 (by decide)))
     with q out same keeps ⟨step, y, y1, ys, now⟩
   have fresh := fresh.since step (by simpa using ⟨desk.stateTwo.symm, desk.stateGap⟩)
   have code' := ready.header .contextualCheckBlockHeader
   rv_run code'
   obtain ⟨now, reason, message⟩ :=
     desk.stored now x1 y1 fresh (stores (r 11 + 4#64)) (stored _ (v := $code) (by decide))
   have before := fresh.message
   have taken := (now.texts.step.owned desk.stateTaken).field 40 8 (by decide)
   rv_heap (desk.reasonCopied (cell := cell) now x1 y1 (by omega) reason host ready.text
     (Cover.heaps $cover) (now.texts.room room 1 (by decide)))
     with q out same keeps ⟨step, u, u1, us, now⟩
   have kept := step.copy taken (by
     simpa using ⟨by region, desk.stateGap.mono_right (by region)⟩)
   have message : readLE out (r 11 + 40#64) 8 = r 11 + 56#64 := by rv_fact
   have code' := ready.header .contextualCheckBlockHeader
   rv_run code'
   rv_heap (desk.messageCopied (cell := cell) now x1 y1 u1 (by omega) message host ready.text
     (Cover.heaps $cover) (now.texts.room room 1 (by decide)))
     with q out same keeps ⟨step, v, v1, vs, now⟩
   have $linked:ident := ready.header .contextualCheckBlockHeader
   $last
   refine (return_third (cell := cell) $cover $site
     ⟨⟨by rv_fact, by rv_fact, by rv_keeps⟩, by rv_fact, by rv_fact, host, ready⟩ (by rv_fact)
     now x1 y1 u1 v1 (by omega)).frozen keep |>.mono ?_
   rintro ⟨_, w, fin⟩ ⟨⟨rfl, w8, now, host, code, done, short⟩, same⟩
   exact ⟨rfl, refused $site $frame (later.frozen same) done (by decide) w8 now host code short⟩))

set_option maxRecDepth 65536 in
/-- The time is after the clock. -/
theorem leads_rejectNew (cover : Cover p lib H shows) (site : Site p H P a x last rest r m)
    (frame : Frame p lib cell r u m) (u18 : u 18 = r 11) (u22 : u 22 = r 2 - 480#64)
    (room : ∃ k, H.room m (k + 10)) :
    Leads p lib ⟨coreRV64ContextualCheckBlockHeaderBase + 610#64, u, m⟩
      (Reached (coreRV64ContextualCheckBlockHeaderBase + 536#64)
        (Refused p lib H cell r 8#64 m)) := by
  reject_inline cover site frame room code' 8#64 0x937da8#64 0x937db8#64 296 12 312 37
    (clear code')

set_option maxRecDepth 65536 in
/-- The time is not after the median time of the previous blocks. -/
theorem leads_rejectOld (cover : Cover p lib H shows) (site : Site p H P a x last rest r m)
    (frame : Frame p lib cell r u m) (u18 : u 18 = r 11) (u22 : u 22 = r 2 - 480#64)
    (room : ∃ k, H.room m (k + 10)) :
    Leads p lib ⟨coreRV64ContextualCheckBlockHeaderBase + 1172#64, u, m⟩
      (Reached (coreRV64ContextualCheckBlockHeaderBase + 536#64)
        (Refused p lib H cell r 4#64 m)) := by
  reject_inline cover site frame room code' 4#64 0x937d28#64 0x937d38#64 168 12 184 30
    (rv_run code' 674)

set_option maxRecDepth 65536 in
/-- The time is too far before the time of the last block of a period. -/
theorem leads_rejectWarp (cover : Cover p lib H shows) (site : Site p H P a x last rest r m)
    (frame : Frame p lib cell r u m) (u18 : u 18 = r 11) (u22 : u 22 = r 2 - 480#64)
    (room : ∃ k, H.room m (k + 10)) :
    Leads p lib ⟨coreRV64ContextualCheckBlockHeaderBase + 1238#64, u, m⟩
      (Reached (coreRV64ContextualCheckBlockHeaderBase + 536#64)
        (Refused p lib H cell r 4#64 m)) := by
  have start : Texts p H (places r) 0 [] m m := .start .refl
  have desk := site.low
  have fresh := site.state
  have texts := site.texts
  have room : ∃ k, H.room m (k + 4) := room.imp fun k all => room_fewer (n := 6) all
  obtain ⟨host, ready, u2, u23, kept, _⟩ := id frame
  have one := texts.text 216 20 (by decide) (b := 0x937d58#64) rfl (by decide) (by decide)
  have two := texts.text 240 55 (by decide) (b := 0x937d70#64) rfl (by decide) (by decide)
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have state := desk.state
  have later : Later p m m := .refl
  have code' := ready.header .contextualCheckBlockHeader
  rv_run code'
  rv_heap (desk.reason (cell := cell) start host ready.text cover.heaps cover.texts one (by decide)
    (start.room room 1 (by decide))) with q out same keeps ⟨step, x, x1, xs, now⟩
  have fresh := fresh.since step (by simpa using ⟨desk.stateOne.symm, desk.stateGap⟩)
  have code' := ready.header .contextualCheckBlockHeader
  rv_run code'
  rv_heap (desk.message (cell := cell) now x1 host ready.text cover.heaps cover.texts two
    (by decide) (now.room room 1 (by decide))) with q out same keeps ⟨step, y, y1, ys, now⟩
  have fresh := fresh.since step (by simpa using ⟨desk.stateTwo.symm, desk.stateGap⟩)
  have code' := ready.header .contextualCheckBlockHeader
  rv_run code'
  rv_heap (desk.invalid (cell := cell) (code := 4#64) .block now x1 y1 (by omega) fresh host
    ready.text cover.heaps (now.room room 2 (by decide)) (few := by decide))
    with q out same keeps ⟨q10, step, now⟩
  refine (return_second (cell := cell) cover site ⟨⟨by rv_fact, by rv_fact, by rv_keeps⟩,
    by rv_fact, by rv_fact, host, ready⟩ q10 now x1 y1 step.2).frozen keep |>.mono ?_
  rintro ⟨_, w, fin⟩ ⟨⟨rfl, w8, now, host, code, done, short⟩, same⟩
  exact ⟨rfl, refused site frame (later.frozen same) done (by decide) w8 now host code short⟩

end BtcLean.Impl.ISA.RV64.Chain.ContextHeader
