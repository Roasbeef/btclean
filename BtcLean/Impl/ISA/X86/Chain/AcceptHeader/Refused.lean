import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Cover
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Inside
import BtcLean.Impl.ISA.X86.Chain.Reached
import BtcLean.Impl.ISA.X86.Chain.Reject
import BtcLean.Impl.ISA.X86.Chain.StateInvalid

/-!
  # The end of a rejection in `AcceptBlockHeader` of Core on x86-64

  At the end of each rejection the function returns the blocks of two strings on the stack.
  One copy of this code sets the result itself. The other one saves the result of `Invalid`
  over the pointer to the state.

  Checked claims:
  * `Inside.desk`, `Inside.turned`, `Inside.deep`: the places of the two strings.
  * `return_inline`, `return_called`: both copies.
  * `refused`: the state keeps the rejection, and the function is about to return false.
  * `leave`: the epilogue returns RAX.
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain hiding Source Handed Host
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {fs a c log code : Word}
  {R : List (Word × Nat)} {d e cost : Nat} {y z : Text} {r u w : Nat → Word} {m mid heap : Memory}
  {shows : Nat → Prop} {g : Flags}

/-- The ranges that a rejection may change: the state and the stack below the saved
registers. -/
abbrev places (r : Nat → Word) : List (Word × Nat) := [(r 2, 72), (r 4 - 17448#64, 17384)]

/-- The registers behind the calls of a rejection. -/
abbrev Rest (r w : Nat → Word) : Prop :=
  w 4 = r 4 - 232#64 ∧ w 5 = r 4 - 8#64 ∧ Forward w

/-- Behind the return of both strings. -/
abbrev Ended (p : Permissions) (H : Heap (UserData p)) (r : Nat → Word) (code : Word) (e : Nat)
    (m : Memory) (v : Nat → Word) (out : Memory) : Prop :=
  v 0 = 0#64 ∧ Rest r v ∧ Settled H (places r) (r 2) code e [] m out

/-- The state is rejected with the code `code`, and the function is about to return false.
Since the memory `m` at the start only the ranges `R` and new blocks have changed. -/
def Refused (p : Permissions) (H : Heap (UserData p)) (fs : Word)
    (R : List (Word × Nat)) (d : Nat) (r : Nat → Word) (code : Word) (m : Memory)
    (v : Nat → Word) (heap : Memory) : Prop :=
  v 0 = 0#64 ∧ Rest r v ∧ Frame p fs r m heap ∧ Frozen (user p) m heap ∧
    Since H [] R d m heap ∧ RejectedState (user p) H (r 2) code m heap

/-- The store of the return address by a call. -/
theorem slot {v : Word} : Changes [(r 4 + 18446744073709551384#64 - 8#64, 8)] m
    (storeLE 8 m (r 4 + 18446744073709551376#64) v) := by region

/-- Prove the facts about the places of a rejection. -/
local macro "site_desk " now:ident site:ident : tactic => `(tactic|
  (have stack := Site.stack $site
   have taken := Since.owned (Texts.step (Inside.texts $now)) (Site.stackTaken $site)
   have verdict := Since.owned (Texts.step (Inside.texts $now)) (Site.state $site).taken
   have object : Owned (reads p) (writes p) 8 (r 2, 72) := (Site.state $site).object
   have stateGap := Site.stateGap $site
   have low : r 4 - 232#64 - 4272#64 = r 4 - 4504#64 := by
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
       | exact verdict
       | exact taken_part taken (by region)
       | (change Owned (reads p) (writes p) _ _; region)))

set_option maxRecDepth 65536 in
/-- The places of the strings. The message is built first. -/
theorem Inside.desk {ts : List Text} (now : Inside p H fs x R d ts r m heap)
    (site : Site p (user p) lib H P genesis I x fs a c cost r m) :
    Desk (user p) H (places r) (r 4 - 232#64) (r 2) (r 4 - 104#64) (r 4 - 136#64) heap := by
  site_desk now site

set_option maxRecDepth 65536 in
/-- The places in the order in which `ValidationState::Invalid` takes the strings. -/
theorem Inside.turned {ts : List Text} (now : Inside p H fs x R d ts r m heap)
    (site : Site p (user p) lib H P genesis I x fs a c cost r m) :
    Desk (user p) H (places r) (r 4 - 232#64) (r 2) (r 4 - 136#64) (r 4 - 104#64) heap := by
  site_desk now site

set_option maxRecDepth 65536 in
/-- The stack for a call of `ValidationState::Invalid`. -/
theorem Inside.deep {ts : List Text} (now : Inside p H fs x R d ts r m heap)
    (site : Site p (user p) lib H P genesis I x fs a c cost r m) :
    Invalid.Deep p H (places r) (r 4 - 232#64) (r 2) (r 4 - 136#64) (r 4 - 104#64) heap := by
  have stack := site.stack
  have stateGap := site.stateGap
  have low : r 4 - 232#64 - 4288#64 = r 4 - 4520#64 := by
    rw [BitVec.sub_sub]
    rfl
  constructor <;> rw [low]
  case taken => exact taken_part (now.texts.step.owned site.stackTaken) (by region)
  case inside => exact ⟨_, .tail _ (.head _), by region⟩
  all_goals region

/-- The rejection began with the memory `mid`. Both strings are returned. -/
theorem refused {v : Nat → Word} (now : Inside p H fs x R d [] r m mid)
    (site : Site p (user p) lib H P genesis I x fs a c cost r m) (all : stackOf r ∈ R)
    (verdict : (r 2, 72) ∈ R)
    (keep : Frozen (user p) mid heap) (done : Ended p H r code e mid v heap) :
    Refused p H fs R (d + e) r code m v heap := by
  obtain ⟨v0, rest, record⟩ := done
  obtain ⟨since, rejected, _⟩ := record.finish
  have stack := site.stack
  have stateGap := site.stateGap
  have saved := now.keep site since (by simp) (b := r 4 - 64#64) (k := 72) (by region) (by
    simpa using ⟨(stateGap.mono (by region)).symm, by region⟩)
  exact ⟨v0, rest, now.frame.copied site.host keep saved, now.same.trans keep,
    now.texts.step.trans since (by simp) (by
      simpa using ⟨.inl ⟨_, _, verdict, .refl⟩, .inl ⟨_, _, all, by region⟩⟩),
    rejected.before now.texts.step⟩

section
variable (now : Inside p H fs x R d [] r m mid)
  (site : Site p (user p) lib H P genesis I x fs a c cost r m)
  (cover : Cover p lib H shows log c) (linked : Code p heap) (rest : Rest r w)
  (record : Settled H (places r) (r 2) code e [y, z] mid heap)
  (y1 : y.at_ = r 4 - 136#64) (z1 : z.at_ = r 4 - 104#64)

include now site cover linked rest record y1 z1

set_option maxRecDepth 65536 in
/-- The copy that sets the result itself. -/
theorem return_inline (w12 : w 12 = r 4 - 104#64) (w13 : w 13 = r 4 - 136#64) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 371#64, w, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs (Ended p H r code e mid)) := by
  have desk := now.desk site
  have host := site.host
  have heaps := cover.header.heaps
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have stack := site.stack
  obtain ⟨w4, w5, df⟩ := rest
  simp only [subLiteral] at desk w12 w13 y1 z1
  have text := linked.checks.text
  have code' := linked.index .acceptBlockHeader
  x_run code'
  obtain ⟨u', v', _, _, texts⟩ := record.1.texts
  x_heap (leads_dropText host text heaps (w4 := by x_fact) (push := slot) (h := texts)
    (mem := by simp) (x1 := y1) (stack := desk.stack) (stackTaken := desk.stackTaken)
    (own := desk.two) (gap := desk.twoGap)) with q out same keeps step
  have record := record.pop (us := []) desk step (by simpa [z1] using desk.oneGap)
  have code' := linked.index .acceptBlockHeader
  x_run code'
  obtain ⟨u', v', _, _, texts⟩ := record.1.texts
  x_heap (leads_dropText host text heaps (w4 := by x_fact) (push := slot) (h := texts)
    (mem := by simp) (x1 := z1) (stack := desk.stack) (stackTaken := desk.stackTaken)
    (own := desk.one) (gap := desk.oneGap)) with q out same keeps step
  have record := record.pop (us := []) desk step (by simp)
  have code' := linked.index .acceptBlockHeader
  x_run code' 198
  exact reached ⟨by x_fact, ⟨by x_fact, by x_fact, by x_fact⟩, record⟩

set_option maxRecDepth 65536 in
/-- The copy behind a call of `ValidationState::Invalid`. The result of that call is in RAX. -/
theorem return_called (w0 : w 0 = 0#64) (w12 : w 12 = r 4 - 104#64)
    (w13 : w 13 = r 4 - 136#64) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 1334#64, w, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs (Ended p H r code e mid)) := by
  have desk := now.desk site
  have host := site.host
  have heaps := cover.header.heaps
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have stack := site.stack
  have stateGap := site.stateGap
  obtain ⟨w4, w5, df⟩ := rest
  simp only [subLiteral] at desk w12 w13 y1 z1
  have text := linked.checks.text
  have code' := linked.index .acceptBlockHeader
  x_run code'
  have own : H.Owned mid (r 4 + 18446744073709551424#64) 1 :=
    taken_part (now.texts.step.owned site.stackTaken) (by region)
  have record := record_store (m := storeLE 1 heap (r 4 + 18446744073709551424#64) 0#64) (k := 1)
    (d := r 4 + 18446744073709551424#64) record (by region) own
    ⟨_, .tail _ (.head _), by region⟩
    (by region) (by simpa [y1, z1] using ⟨by region, by region⟩)
  obtain ⟨u', v', _, _, texts⟩ := record.1.texts
  x_heap (leads_dropText host text heaps (w4 := by x_fact) (push := slot) (h := texts)
    (mem := by simp) (x1 := y1) (stack := desk.stack) (stackTaken := desk.stackTaken)
    (own := desk.two) (gap := desk.twoGap)) with q out same keeps step
  have copy := drop_copy texts (by simp) step own (by region)
  have kept : readLE out (r 4 + 18446744073709551424#64) 1 = 0#64 := by
    x_fact
    rfl
  have record := record.pop (us := []) desk step (by simpa [z1] using desk.oneGap)
  have code' := linked.index .acceptBlockHeader
  x_run code'
  obtain ⟨u', v', _, _, texts⟩ := record.1.texts
  x_heap (leads_dropText host text heaps (w4 := by x_fact) (push := slot) (h := texts)
    (mem := by simp) (x1 := z1) (stack := desk.stack) (stackTaken := desk.stackTaken)
    (own := desk.one) (gap := desk.oneGap)) with q out same keeps step
  have copy := drop_copy texts (by simp) step own (by region)
  have kept : readLE out (r 4 + 18446744073709551424#64) 1 = 0#64 := by
    x_fact
    rfl
  have record := record.pop (us := []) desk step (by simp)
  have code' := linked.index .acceptBlockHeader
  x_run code' 198
  exact reached ⟨by x_fact, ⟨by x_fact, by x_fact, by x_fact⟩, record⟩

end

set_option maxRecDepth 65536 in
/-- The epilogue returns RAX. -/
theorem leave {v : Word} {post : State → Prop}
    (site : Site p (user p) lib H P genesis I x fs a c cost r m)
    (frame : Frame p fs r m heap) (rest : Rest r u) (u0 : u 0 = v)
    (next : ∀ q f, q 0 = v → q 4 = r 4 + 8#64 → Keeps saved q r → Forward q →
      Leads p lib ⟨readLE m (r 4) 8, q, f, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 198#64, u, g, heap, fs⟩ post := by
  have ⟨guard, guardFixed, keep, _, _⟩ := site.host
  have stack := site.stack
  have top := site.top
  have link := site.link
  obtain ⟨linked, back, s5, s15, s14, s13, s12, s3, sg⟩ := frame
  obtain ⟨u4, u5, df⟩ := rest
  have code' := linked.index .acceptBlockHeader
  x_run code'
  x_run code'
  refine next _ _ ?_ ?_ ?_ ?_
  · x_fact
  · x_fact
  · x_keeps
  · x_fact

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
