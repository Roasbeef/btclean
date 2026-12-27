import BtcLean.Impl.ISA.X86.Chain.ContextHeader.RejectEnd

/-!
  # The rejections for the time of a header in Core on x86-64

  Checked claims:
  * `leads_rejectOld`, `leads_rejectWarp`: the state records
    `BLOCK_INVALID_HEADER`.
  * `leads_rejectNew`: the state records `BLOCK_TIME_FUTURE`.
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
  {r u w : Nat → Word} {g : Flags} {shows : Nat → Prop} {y z : Text} {c : Nat}

/-- Run one of the two rejections that call `ValidationState::Invalid`. The message
has `n` bytes at the offset `i` of the long texts, and the reason has `k` bytes at
the offset `j` of the short ones. The step `last` leads to the code that both share. -/
local macro "reject_called " host:ident cover:ident site:ident frame:ident room:ident u3:ident
    linked:ident code:term:max b1:term:max b2:term:max i:num n:num j:num k:num last:tactic :
    tactic => `(tactic|
  (have start : Texts (user p) H (places r) 0 [] m m := .start .refl
   have desk := Site.low $site
   have turned := Site.turned $site
   have deep := Site.deep $site
   have fresh := Site.state $site
   have room : ∃ k, H.room m (k + 4) := ($room).imp fun k all => room_fewer (n := 6) all
   have u3 := $u3
   obtain ⟨linked, u4, u5, df, _, _, _, _, _, _, _, _⟩ := id $frame
   have one := (Site.texts $site).text $i $n (by decide) (b := $b1) rfl (by decide) (by decide)
   have two := (Site.reasons $site).text $j $k (by decide) (b := $b2) rfl (by decide) (by decide)
   have ⟨guard, guardFixed, keep, _, _⟩ := $host
   have stack := Site.stack $site
   have later : Frozen (user p) m m := .refl
   simp only [subLiteral] at desk turned deep
   have text := linked.text
   have code' := linked.header .contextualCheckBlockHeader
   x_run code'
   x_heap (leads_firstText $host text (Cover.heaps $cover) (w4 := by x_fact) (push := slot)
     (desk := desk) (h := start) (texts := Cover.texts $cover) (text := one) (small := by decide)
     (room := start.room room 1 (by decide))) with q out same keeps ⟨step, x, x1, xs, now⟩
   have fresh := fresh.since step (by simpa using ⟨desk.stateOne.symm, desk.stateGap⟩)
   have code' := linked.header .contextualCheckBlockHeader
   x_run code'
   x_heap (leads_secondText $host text (Cover.heaps $cover) (w4 := by x_fact) (push := slot)
     (desk := desk) (h := now) (x1 := x1) (texts := Cover.texts $cover) (text := two)
     (small := by decide) (room := now.room room 1 (by decide)))
     with q out same keeps ⟨step, y, y1, ys, now⟩
   have fresh := fresh.since step (by simpa using ⟨desk.stateTwo.symm, desk.stateGap⟩)
   have now := reorder now (us := [x, y]) (.swap ..)
   have code' := linked.header .contextualCheckBlockHeader
   x_run code'
   x_heap (leads_invalid (code := $code) .block $host text (Cover.heaps $cover)
     (w4 := by x_fact) (push := slot) (desk := turned) (deep := deep) (h := now) (x1 := y1)
     (y1 := x1) (small := by omega) (fresh := fresh) (room := now.room room 2 (by decide))
     (few := by decide)) with q out same keeps ⟨q0, step, now⟩
   have now := reorder_settled now (us := [y, x]) (.swap ..)
   have $linked := linked.header .contextualCheckBlockHeader
   $last
   refine (return_called $host $cover $site linked ⟨by x_fact, by x_fact, by x_fact⟩ (by x_fact)
     (by x_fact) (by x_fact) now (by simpa only [subLiteral] using y1)
     (by simpa only [subLiteral] using x1)).frozen keep |>.mono ?_
   rintro ⟨_, w, _, fin, _⟩ ⟨⟨at_, base, w0, rest, done⟩, same⟩
   exact ⟨at_, base, refused $host $site $frame (later.frozen same) done (by decide) w0 rest⟩))

set_option maxRecDepth 65536 in
/-- The time is after the clock. -/
theorem leads_rejectNew (host : Host p lib fs) (cover : Cover p lib H shows)
    (site : Site p H P a x last rest r m) (frame : Frame p fs r m0 u m) (u3 : u 3 = r 6)
    (room : ∃ k, H.room m (k + 10)) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockHeaderBase + 784#64, u, g, m, fs⟩
      (Reached (coreAMD64ContextualCheckBlockHeaderBase + 744#64) fs
        (Refused p fs H r m0 8#64 m)) := by
  reject_called host cover site frame room u3 code' 8#64 0xc12d50#64 0xc16bfd#64 88 37 127 12
    (clear code')

set_option maxRecDepth 65536 in
/-- The time is too far before the time of the last block of a period. -/
theorem leads_rejectWarp (host : Host p lib fs) (cover : Cover p lib H shows)
    (site : Site p H P a x last rest r m) (frame : Frame p fs r m0 u m) (u3 : u 3 = r 6)
    (room : ∃ k, H.room m (k + 10)) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockHeaderBase + 1737#64, u, g, m, fs⟩
      (Reached (coreAMD64ContextualCheckBlockHeaderBase + 744#64) fs
        (Refused p fs H r m0 4#64 m)) := by
  reject_called host cover site frame room u3 code' 4#64 0xc12d18#64 0xc16be8#64 32 55 106 20
    (x_run code' 850)

set_option maxRecDepth 65536 in
/-- The time is not after the median time of the previous blocks. -/
theorem leads_rejectOld (host : Host p lib fs) (cover : Cover p lib H shows)
    (site : Site p H P a x last rest r m) (frame : Frame p fs r m0 u m) (u3 : u 3 = r 6)
    (room : ∃ k, H.room m (k + 10)) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockHeaderBase + 1624#64, u, g, m, fs⟩
      (Reached (coreAMD64ContextualCheckBlockHeaderBase + 744#64) fs
        (Refused p fs H r m0 4#64 m)) := by
  have start : Texts (user p) H (places r) 0 [] m m := .start .refl
  have desk := site.low
  have fresh := site.state
  have room : ∃ k, H.room m (k + 4) := room.imp fun k all => room_fewer (n := 6) all
  obtain ⟨linked, u4, u5, df, _, _, _, _, _, _, _, _⟩ := id frame
  have one := site.texts.text 0 30 (by decide) (b := 0xc12cf8#64) rfl (by decide) (by decide)
  have two := site.reasons.text 93 12 (by decide) (b := 0xc16bdb#64) rfl (by decide) (by decide)
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have stack := site.stack
  have state : Owned (reads p) (writes p) 8 (r 6, 72) := desk.state
  have later : Frozen (user p) m m := .refl
  simp only [subLiteral] at desk
  have text := linked.text
  have code' := linked.header .contextualCheckBlockHeader
  x_run code'
  x_heap (leads_firstText host text cover.heaps (w4 := by x_fact) (push := slot) (desk := desk)
    (h := start) (texts := cover.texts) (text := one) (small := by decide)
    (room := start.room room 1 (by decide))) with q out same keeps ⟨step, x, x1, xs, now⟩
  have fresh := fresh.since step (by simpa using ⟨desk.stateOne.symm, desk.stateGap⟩)
  have code' := linked.header .contextualCheckBlockHeader
  x_run code'
  x_heap (leads_secondText host text cover.heaps (w4 := by x_fact) (push := slot) (desk := desk)
    (h := now) (x1 := x1) (texts := cover.texts) (text := two) (small := by decide)
    (room := now.room room 1 (by decide))) with q out same keeps ⟨step, y, y1, ys, now⟩
  have fresh := fresh.since step (by simpa using ⟨desk.stateTwo.symm, desk.stateGap⟩)
  have code' := linked.header .contextualCheckBlockHeader
  x_run code'
  obtain ⟨now, reason, message⟩ :=
    desk.stored now x1 y1 fresh (stores (r 6 + 4#64)) (stored _ (v := 4#64) (by decide))
  have before := fresh.message
  have taken := (now.texts.step.owned desk.stateTaken).field 40 8 (by decide)
  x_heap (leads_copyOne host text cover.heaps (w4 := by x_fact) (push := slot) (desk := desk)
    (h := now) (x1 := x1) (y1 := y1) (t := y) (w6 := by simp only [↓readPut, y1])
    (mem := .head _) (small := by omega) (empty := reason)
    (room := now.texts.room room 1 (by decide))) with q out same keeps ⟨step, u, u1, us, now⟩
  have kept := step.copy taken (by simpa using ⟨by region, desk.stateGap.mono_right (by region)⟩)
  have message : readLE out (r 6 + 40#64) 8 = r 6 + 56#64 := by x_fact
  have code' := linked.header .contextualCheckBlockHeader
  x_run code'
  x_heap (leads_copyTwo host text cover.heaps (w4 := by x_fact) (push := slot) (desk := desk)
    (h := now) (x1 := x1) (y1 := y1) (u1 := u1) (t := x) (w6 := by simp only [↓readPut, x1])
    (mem := .tail _ (.head _)) (small := by omega) (empty := message)
    (room := now.texts.room room 1 (by decide))) with q out same keeps ⟨step, v, v1, vs, now⟩
  have mode := now.mode
  have code' := linked.header .contextualCheckBlockHeader
  x_run code' 1716
  have now := settled desk now x1 y1 u1 v1 (by omega) (stores (r 6))
    (stored _ (v := 1#64) (by decide))
  x_run code' 1716
  refine (return_inline host cover site linked ⟨by x_fact, by x_fact, by x_fact⟩ (by x_fact)
    (by x_fact) now (by simpa only [subLiteral] using y1)
    (by simpa only [subLiteral] using x1)).frozen keep |>.mono ?_
  rintro ⟨_, w, _, fin, _⟩ ⟨⟨rfl, rfl, w0, rest, done⟩, same⟩
  exact ⟨rfl, rfl, refused host site frame (later.frozen same) done (by decide) w0 rest⟩

end BtcLean.Impl.ISA.X86.Chain.ContextHeader
