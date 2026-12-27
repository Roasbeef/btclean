import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.AskLog
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Invalid

/-!
  # The messages about the previous block in `AcceptBlockHeader` of Core on x86-64

  The function writes the block hash and the hash of the previous header into the log. The code
  has this part three times: for a previous header that the index does not have, for a previous
  block that failed, and for a block before it that failed.

  Checked claims:
  * `tell_missing`, `tell_failed`, `tell_branch`: after the message the function is in front of
    the rejection, and the state is still fresh.
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain hiding Source Handed Host
open BtcLean.Impl.ISA.RV64.Chain.AcceptHeader (acceptCost)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {fs a c log : Word}
  {R : List (Word × Nat)} {d : Nat} {r u : Nat → Word} {m heap : Memory}
  {shows : Nat → Prop} {g : Flags}

/-- The registers and the memory behind a message. The state is still fresh. -/
def Told (p : Permissions) (H : Heap (UserData p)) (fs : Word) (x : BlockHeader)
    (R : List (Word × Nat)) (d : Nat) (r : Nat → Word) (m : Memory) (v : Nat → Word)
    (out : Memory) : Prop :=
  (Rejecting r v out ∧ v 13 = r 4 - 136#64) ∧ Inside p H fs x R d [] r m out ∧
    FreshState (user p) H (r 2) out

/-- Write the message. The function has kept the address of the hash of the previous header. -/
local macro "tell_two " now:ident site:ident cover:ident all:ident fresh:ident regs:ident
    u14:ident s1:ident format:term:max stop:num : tactic => `(tactic|
  (obtain ⟨⟨⟨u4, u5, df⟩, u12, s2⟩, u13⟩ := $regs
   have u14 := $u14
   have s1 := $s1
   have stack := Site.stack $site
   have now := $now
   have ⟨guard, guardFixed, keep, bytes, null⟩ := Site.host $site
   have object := (Site.header $site).object.user.1
   simp only [subLiteral] at s1 s2
   have code' := now.frame.code.index .acceptBlockHeader
   x_run code'
   x_heap (now.hashText $site $cover $all (few := by omega) (b := r 4 - 104#64)
     (slot := .inl rfl) (free := by simp) (w7 := by x_fact)
     (shown := by simp only [↓readPut]; region)) with q3 out3 same3 keeps3
     ⟨stay3, locals3, y, y1, small, next3⟩
   have now := next3 same3
   have fresh := now.fresh $site $fresh stay3
   have s2 := state_kept locals3 s2
   have code' := now.frame.code.index .acceptBlockHeader
   x_run code'
   x_heap (now.hashText $site $cover $all (few := by omega) (b := r 4 - 136#64)
     (slot := .inr rfl) (free := by simpa [y1] using by bv_omega) (w7 := by x_fact))
     with q4 out4 same4 keeps4 ⟨stay4, locals4, z, z1, small', next4⟩
   have now := next4 same4
   have fresh := now.fresh $site fresh stay4
   have s2 := state_kept locals4 s2
   have code' := now.frame.code.index .acceptBlockHeader
   x_run code'
   x_heap (now.tellTwo $site $cover $all (few := by omega) (mem := .head _)
     (mem' := .tail _ (.head _)) (small := small') (small' := small) (at_ := z1) (at' := y1)
     (w4 := by x_fact) (names := ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩)
     (format := $format)) with q5 out5 same5 keeps5 ⟨next5, stay5, locals5⟩
   have now := next5 same5
   have fresh := now.fresh $site fresh stay5
   have s2 := state_kept locals5 s2
   have code' := now.frame.code.index .acceptBlockHeader
   x_run code'
   x_heap (now.drop (us := []) $site $cover $all (at_ := z1) (w4 := by x_fact)
     (w7 := by x_fact)) with q6 out6 same6 keeps6 ⟨next6, stay6, locals6⟩
   have now := next6 same6
   have fresh := now.fresh $site fresh stay6
   have s2 := state_kept locals6 s2
   have code' := now.frame.code.index .acceptBlockHeader
   x_run code'
   x_heap (now.drop (us := []) $site $cover $all (at_ := y1) (w4 := by x_fact)
     (w7 := by x_fact)) with q7 out7 same7 keeps7 ⟨next7, stay7, locals7⟩
   have now := next7 same7
   have fresh := now.fresh $site fresh stay7
   have s2 := state_kept locals7 s2
   refine reached (pc := _ + $stop) ⟨⟨⟨⟨by x_fact, by x_fact, by x_fact⟩, by x_fact,
     by simpa only [subLiteral] using s2⟩, by x_fact⟩, now.less (by omega), fresh⟩))

set_option maxRecDepth 65536 in
/-- The previous header is not in the index. -/
theorem tell_missing (now : Inside p H fs x R d [] r m heap)
    (site : Site p lib H P genesis I x fs a c r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (fresh : FreshState (user p) H (r 2) heap) (few : d + 12 ≤ acceptCost I)
    (regs : Rejecting r u heap ∧ u 13 = r 4 - 136#64) (u14 : u 14 = r 4 - 168#64)
    (s1 : readLE heap (r 4 - 232#64) 8 = r 6 + 4#64) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 1867#64, u, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 1972#64) fs
        (Told p H fs x R (d + 12) r m)) := by
  tell_two now site cover all fresh regs u14 s1 (.inl (by x_fact)) 1972

set_option maxRecDepth 65536 in
/-- The previous block failed. -/
theorem tell_failed (now : Inside p H fs x R d [] r m heap)
    (site : Site p lib H P genesis I x fs a c r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (fresh : FreshState (user p) H (r 2) heap) (few : d + 12 ≤ acceptCost I)
    (regs : Rejecting r u heap ∧ u 13 = r 4 - 136#64) (u14 : u 14 = r 4 - 168#64)
    (s1 : readLE heap (r 4 - 232#64) 8 = r 6 + 4#64) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 1176#64, u, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 1281#64) fs
        (Told p H fs x R (d + 12) r m)) := by
  tell_two now site cover all fresh regs u14 s1 (.inr (by x_fact)) 1281

set_option maxRecDepth 65536 in
/-- A block before the previous block failed. -/
theorem tell_branch (now : Inside p H fs x R d [] r m heap)
    (site : Site p lib H P genesis I x fs a c r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (fresh : FreshState (user p) H (r 2) heap) (few : d + 12 ≤ acceptCost I)
    (regs : Rejecting r u heap ∧ u 13 = r 4 - 136#64) (u14 : u 14 = r 4 - 168#64)
    (s1 : readLE heap (r 4 - 232#64) 8 = r 6 + 4#64) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 1673#64, u, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 1778#64) fs
        (Told p H fs x R (d + 12) r m)) := by
  tell_two now site cover all fresh regs u14 s1 (.inr (by x_fact)) 1778

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
