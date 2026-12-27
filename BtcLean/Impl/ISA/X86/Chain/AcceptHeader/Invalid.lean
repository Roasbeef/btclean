import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Calls
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Refused

/-!
  # The rejections of `AcceptBlockHeader` in Core on x86-64

  Four checks of the function itself use `ValidationState::Invalid`. The message is always
  empty, and the function builds it before the reason. The compiler inlined two of the calls,
  and it made two copies of the code for the previous block that failed.

  Checked claims:
  * `reject_known`: the block of the header failed before, with `BLOCK_CACHED_INVALID`.
  * `reject_work`: nobody checked the work of the chain, with `BLOCK_HEADER_LOW_WORK`.
  * `reject_missing`: the previous header is not in the index, with `BLOCK_MISSING_PREV`.
  * `reject_failed`, `reject_branch`: a previous block failed, with `BLOCK_INVALID_PREV`.
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain hiding Source Handed Host
open BtcLean.Impl.ISA.RV64.Chain.AcceptHeader (acceptCost)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {fs a c log : Word}
  {R : List (Word × Nat)} {d : Nat} {r w : Nat → Word} {m heap out : Memory}
  {shows : Nat → Prop} {g : Flags}

/-- A store of four bytes. -/
private theorem stores (a : Word) {v : Word} : Changes [(a, 4)] m (storeLE 4 m a v) := by region

/-- A small number is read back. -/
private theorem stored (a : Word) {v : Word} (small : (v.setWidth 32).setWidth 64 = v) :
    readLE (storeLE 4 m a v) a 4 = v := by
  x_fact
  rw [BitVec.ushiftRight_zero, small]

/-- The local variable with the address of the state survives a step elsewhere. -/
private theorem kept {S : List (Word × Nat)} {k : Nat} (step : Since H [] S k heap out)
    (taken : H.Owned heap (r 4 - 17448#64) 17456)
    (s2 : readLE heap (r 4 + 18446744073709551424#64) 8 = r 2)
    (gap : ∀ q ∈ S, Apart q (r 4 + 18446744073709551424#64, 8)) :
    readLE out (r 4 + 18446744073709551424#64) 8 = r 2 := by
  have copy := step.copy (taken_part taken (by region)) gap
  x_fact

/-- The registers and the local variable in front of a rejection. -/
def Rejecting (r u : Nat → Word) (heap : Memory) : Prop :=
  Rest r u ∧ u 12 = r 4 - 104#64 ∧ readLE heap (r 4 - 192#64) 8 = r 2

/-- Run a copy of the code with the inlined call. -/
local macro "reject_inline " now:ident site:ident cover:ident all:ident verdict:ident
    fresh:ident few:ident regs:ident one:ident code:term:max : tactic => `(tactic|
  (obtain ⟨⟨w4, w5, df⟩, w12, s2⟩ := $regs
   have linked := Frame.code (Inside.frame $now)
   have start : Texts (user p) H (places r) 0 [] heap heap := .start .refl
   have desk := Inside.desk $now $site
   have fresh := $fresh
   have room : ∃ k, H.room heap (k + 4) := Inside.room $now $site 4 $few
   have host := Site.host $site
   have heaps := HeaderCover.heaps (Cover.header $cover)
   have texts := HeaderCover.texts (Cover.header $cover)
   have empty := linked.empty.text 0 0 (by decide) (b := 0xdae27c#64) rfl (by decide)
     (by decide)
   have ⟨guard, guardFixed, keep, _, _⟩ := host
   have stack := Site.stack $site
   have stateGap := Site.stateGap $site
   have taken := Since.owned (Texts.step (Inside.texts $now)) (Site.stackTaken $site)
   have state : Owned (reads p) (writes p) 8 (r 2, 72) := desk.state
   have later : Frozen (user p) heap heap := .refl
   simp only [subLiteral] at desk w12 s2
   have text := linked.checks.text
   have code' := linked.index .acceptBlockHeader
   x_run code'
   x_heap (leads_firstText host text heaps (w4 := by x_fact) (push := slot) (desk := desk)
     (h := start) (texts := texts) (text := empty) (small := by decide)
     (room := start.room room 1 (by decide))) with q out same keeps ⟨step, x, x1, xs, now⟩
   have fresh := fresh.since step (by simpa using ⟨desk.stateOne.symm, desk.stateGap⟩)
   have s2 := kept step taken s2 (by simpa using ⟨by region, by region⟩)
   have taken := step.owned taken
   have code' := linked.index .acceptBlockHeader
   x_run code'
   x_heap (leads_secondText host text heaps (w4 := by x_fact) (push := slot) (desk := desk)
     (h := now) (x1 := x1) (texts := texts) (text := $one) (small := by decide)
     (room := now.room room 1 (by decide))) with q out same keeps ⟨step, y, y1, ys, now⟩
   have fresh := fresh.since step (by simpa using ⟨desk.stateTwo.symm, desk.stateGap⟩)
   have s2 := kept step taken s2 (by simpa using ⟨by region, by region⟩)
   have code' := linked.index .acceptBlockHeader
   x_run code'
   obtain ⟨now, reason, message⟩ :=
     desk.stored now x1 y1 fresh (stores (r 2 + 4#64)) (stored _ (v := $code) (by decide))
   have before := fresh.message
   have taken := (now.texts.step.owned desk.stateTaken).field 40 8 (by decide)
   x_heap (leads_copyOne host text heaps (w4 := by x_fact) (push := slot) (desk := desk)
     (h := now) (x1 := x1) (y1 := y1) (t := y) (w6 := by simp only [↓readPut, y1])
     (mem := .head _) (small := by omega) (empty := reason)
     (room := now.texts.room room 1 (by decide))) with q out same keeps ⟨step, u, u1, us, now⟩
   have copy := step.copy taken (by simpa using ⟨by region, desk.stateGap.mono_right (by region)⟩)
   have message : readLE out (r 2 + 40#64) 8 = r 2 + 56#64 := by x_fact
   have code' := linked.index .acceptBlockHeader
   x_run code'
   x_heap (leads_copyTwo host text heaps (w4 := by x_fact) (push := slot) (desk := desk)
     (h := now) (x1 := x1) (y1 := y1) (u1 := u1) (t := x) (w6 := by simp only [↓readPut, x1])
     (mem := .tail _ (.head _)) (small := by omega) (empty := message)
     (room := now.texts.room room 1 (by decide))) with q out same keeps ⟨step, v, v1, vs, now⟩
   have mode := now.mode
   have code' := linked.index .acceptBlockHeader
   x_run code' 371
   have now := settled desk now x1 y1 u1 v1 (by omega) (stores (r 2))
     (stored _ (v := 1#64) (by decide))
   x_run code' 371
   refine (return_inline $now $site $cover linked ⟨by x_fact, by x_fact, by x_fact⟩ now
     (by simpa only [subLiteral] using y1) (by simpa only [subLiteral] using x1) (by x_fact)
     (by x_fact)).frozen keep |>.mono ?_
   rintro _ ⟨⟨at_, base, done⟩, same⟩
   exact ⟨at_, base, refused $now $site $all $verdict (later.frozen same) done⟩))

/-- Run a copy of the code with a call of `ValidationState::Invalid`. The last tactic goes to
the return of the strings. -/
local macro "reject_called " now:ident site:ident cover:ident all:ident verdict:ident
    fresh:ident few:ident regs:ident one:ident code:term:max linked:ident last:tactic :
    tactic => `(tactic|
  (obtain ⟨⟨⟨w4, w5, df⟩, w12, s2⟩, w13⟩ := $regs
   have linked := Frame.code (Inside.frame $now)
   have start : Texts (user p) H (places r) 0 [] heap heap := .start .refl
   have desk := Inside.desk $now $site
   have turned := Inside.turned $now $site
   have deep := Inside.deep $now $site
   have fresh := $fresh
   have room : ∃ k, H.room heap (k + 4) := Inside.room $now $site 4 $few
   have host := Site.host $site
   have heaps := HeaderCover.heaps (Cover.header $cover)
   have texts := HeaderCover.texts (Cover.header $cover)
   have empty := linked.empty.text 0 0 (by decide) (b := 0xdae27c#64) rfl (by decide)
     (by decide)
   have ⟨guard, guardFixed, keep, _, _⟩ := host
   have stack := Site.stack $site
   have stateGap := Site.stateGap $site
   have taken := Since.owned (Texts.step (Inside.texts $now)) (Site.stackTaken $site)
   have later : Frozen (user p) heap heap := .refl
   simp only [subLiteral] at desk turned deep w12 w13 s2
   have text := linked.checks.text
   have code' := linked.index .acceptBlockHeader
   x_run code'
   x_heap (leads_firstText host text heaps (w4 := by x_fact) (push := slot) (desk := desk)
     (h := start) (texts := texts) (text := empty) (small := by decide)
     (room := start.room room 1 (by decide))) with q out same keeps ⟨step, x, x1, xs, now⟩
   have fresh := fresh.since step (by simpa using ⟨desk.stateOne.symm, desk.stateGap⟩)
   have s2 := kept step taken s2 (by simpa using ⟨by region, by region⟩)
   have taken := step.owned taken
   have code' := linked.index .acceptBlockHeader
   x_run code'
   x_heap (leads_secondText host text heaps (w4 := by x_fact) (push := slot) (desk := desk)
     (h := now) (x1 := x1) (texts := texts) (text := $one) (small := by decide)
     (room := now.room room 1 (by decide))) with q out same keeps ⟨step, y, y1, ys, now⟩
   have fresh := fresh.since step (by simpa using ⟨desk.stateTwo.symm, desk.stateGap⟩)
   have s2 := kept step taken s2 (by simpa using ⟨by region, by region⟩)
   have now := reorder now (us := [x, y]) (.swap ..)
   have code' := linked.index .acceptBlockHeader
   x_run code'
   x_heap (leads_invalid (code := $code) .block host text heaps (w4 := by x_fact)
     (push := slot) (desk := turned) (deep := deep) (h := now) (x1 := y1) (y1 := x1)
     (small := by omega) (fresh := fresh) (room := now.room room 2 (by decide))
     (few := by decide)) with q out same keeps ⟨q0, step, now⟩
   have now := reorder_settled now (us := [y, x]) (.swap ..)
   have $linked:ident := linked.index .acceptBlockHeader
   $last
   refine (return_called $now $site $cover linked ⟨by x_fact, by x_fact, by x_fact⟩ now
     (by simpa only [subLiteral] using y1) (by simpa only [subLiteral] using x1) (by x_fact)
     (by x_fact) (by x_fact)).frozen keep |>.mono ?_
   rintro _ ⟨⟨at_, base, done⟩, same⟩
   exact ⟨at_, base, refused $now $site $all $verdict (later.frozen same) done⟩))

set_option maxRecDepth 65536 in
/-- The block of the header failed before. -/
theorem reject_known (now : Inside p H fs x R d [] r m heap)
    (site : Site p lib H P genesis I x fs a c r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 2, 72) ∈ R) (fresh : FreshState (user p) H (r 2) heap)
    (few : d + 4 ≤ acceptCost I) (regs : Rejecting r w heap) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 684#64, w, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs
        (Refused p H fs R (d + 4) r 3#64 m)) := by
  have one := now.frame.code.duplicate.text 0 9 (by decide) (b := 0xc168e5#64) rfl (by decide)
    (by decide)
  reject_inline now site cover all verdict fresh few regs one 3#64

set_option maxRecDepth 65536 in
/-- Nobody checked the proof of work of the whole chain. -/
theorem reject_work (now : Inside p H fs x R d [] r m heap)
    (site : Site p lib H P genesis I x fs a c r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 2, 72) ∈ R) (fresh : FreshState (user p) H (r 2) heap)
    (few : d + 4 ≤ acceptCost I) (regs : Rejecting r w heap) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 288#64, w, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs
        (Refused p H fs R (d + 4) r 10#64 m)) := by
  have one := now.frame.code.reasons.text 31 20 (by decide) (b := 0xc16e09#64) rfl (by decide)
    (by decide)
  reject_inline now site cover all verdict fresh few regs one 10#64

set_option maxRecDepth 65536 in
/-- The previous header is not in the index. -/
theorem reject_missing (now : Inside p H fs x R d [] r m heap)
    (site : Site p lib H P genesis I x fs a c r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 2, 72) ∈ R) (fresh : FreshState (user p) H (r 2) heap)
    (few : d + 4 ≤ acceptCost I) (regs : Rejecting r w heap ∧ w 13 = r 4 - 136#64) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 1972#64, w, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs
        (Refused p H fs R (d + 4) r 6#64 m)) := by
  have one := now.frame.code.reasons.text 0 18 (by decide) (b := 0xc16dea#64) rfl (by decide)
    (by decide)
  reject_called now site cover all verdict fresh few regs one 6#64 code'
    (x_run code' 1334)

set_option maxRecDepth 65536 in
/-- The previous block failed. -/
theorem reject_failed (now : Inside p H fs x R d [] r m heap)
    (site : Site p lib H P genesis I x fs a c r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 2, 72) ∈ R) (fresh : FreshState (user p) H (r 2) heap)
    (few : d + 4 ≤ acceptCost I) (regs : Rejecting r w heap ∧ w 13 = r 4 - 136#64) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 1281#64, w, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs
        (Refused p H fs R (d + 4) r 7#64 m)) := by
  have one := now.frame.code.reasons.text 19 11 (by decide) (b := 0xc16dfd#64) rfl (by decide)
    (by decide)
  reject_called now site cover all verdict fresh few regs one 7#64 code'
    (clear code')

set_option maxRecDepth 65536 in
/-- A block before the previous block failed. -/
theorem reject_branch (now : Inside p H fs x R d [] r m heap)
    (site : Site p lib H P genesis I x fs a c r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 2, 72) ∈ R) (fresh : FreshState (user p) H (r 2) heap)
    (few : d + 4 ≤ acceptCost I) (regs : Rejecting r w heap ∧ w 13 = r 4 - 136#64) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 1778#64, w, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs
        (Refused p H fs R (d + 4) r 7#64 m)) := by
  have one := now.frame.code.reasons.text 19 11 (by decide) (b := 0xc16dfd#64) rfl (by decide)
    (by decide)
  reject_called now site cover all verdict fresh few regs one 7#64 code'
    (x_run code' 1334)

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
