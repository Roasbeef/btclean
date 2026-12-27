import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.TellTwo

/-!
  # The rejections about the previous block in `AcceptBlockHeader` of Core on x86-64

  Checked claims:
  * `refuse_missing`, `refuse_failed`, `refuse_branch`: with or without a message, the function
    returns false and the state is rejected.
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

/-- What the function keeps for these rejections: the block hash in R14, and in the frame the
state and the place of the previous block hash. -/
def Asking (r u : Nat → Word) (heap : Memory) : Prop :=
  Rest r u ∧ u 14 = r 4 - 168#64 ∧ readLE heap (r 4 - 192#64) 8 = r 2 ∧
    readLE heap (r 4 - 232#64) 8 = r 6 + 4#64

/-- The local variable with the place of the previous block hash survives a call. -/
theorem parent_kept {r : Nat → Word} {heap out : Memory}
    (copy : Copy heap out (r 4 + 18446744073709551384#64) (r 4 + 18446744073709551384#64) 64)
    (s1 : readLE heap (r 4 + 18446744073709551384#64) 8 = r 6 + 4#64) :
    readLE out (r 4 + 18446744073709551384#64) 8 = r 6 + 4#64 := by x_fact

/-- Ask the log, write the message if it wants one, and reject the header. -/
local macro "refuse_parent " now:ident site:ident cover:ident all:ident verdict:ident
    fresh:ident regs:ident reject:ident tell:ident : tactic => `(tactic|
  (obtain ⟨⟨u4, u5, df⟩, u14, s2, s1⟩ := $regs
   have now := $now
   have stack := Site.stack $site
   have ⟨guard, guardFixed, keep, bytes, null⟩ := Site.host $site
   have code' := now.frame.code.index .acceptBlockHeader
   simp only [subLiteral] at s1 s2
   x_run code'
   x_heap (now.tell $site $cover $all (few := by omega) (f := .accept) (quiet := rfl)
     (arguments := ⟨by x_fact, by x_fact⟩)) with q2 out2 same2 keeps2 ⟨next2, stay, locals⟩
   have now := next2 same2
   have fresh := now.fresh $site $fresh stay
   have s1 := parent_kept locals s1
   have s2 := state_kept locals s2
   have code' := now.frame.code.index .acceptBlockHeader
   x_run code'
   refine leads_branch (fun _ => ?_) fun _ => ?_
   · exact $reject (now.less (e := d + 16) (by omega)) $site $cover $all $verdict fresh
       (by omega) ⟨⟨⟨by x_fact, by x_fact, by x_fact⟩, by x_fact,
         by simpa only [subLiteral] using s2⟩, by x_fact⟩
   · refine from_there ($tell now $site $cover $all fresh (by omega)
       ⟨⟨⟨by x_fact, by x_fact, by x_fact⟩, by x_fact, by simpa only [subLiteral] using s2⟩,
         by x_fact⟩ (by x_fact) (by simpa only [subLiteral] using s1)) ?_
     rintro v g out ⟨regs, now, fresh⟩
     exact $reject (now.less (e := d + 16) (by omega)) $site $cover $all $verdict fresh
       (by omega) regs))

set_option maxRecDepth 65536 in
/-- The previous header is not in the index. -/
theorem refuse_missing (now : Inside p H fs x R d [] r m heap)
    (site : Site p lib H P genesis I x fs a c r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 2, 72) ∈ R) (fresh : FreshState (user p) H (r 2) heap)
    (few : d + 20 ≤ acceptCost I) (regs : Asking r u heap) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 1840#64, u, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs
        (Refused p H fs R (d + 20) r 6#64 m)) := by
  refuse_parent now site cover all verdict fresh regs reject_missing tell_missing

set_option maxRecDepth 65536 in
/-- The previous block failed. -/
theorem refuse_failed (now : Inside p H fs x R d [] r m heap)
    (site : Site p lib H P genesis I x fs a c r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 2, 72) ∈ R) (fresh : FreshState (user p) H (r 2) heap)
    (few : d + 20 ≤ acceptCost I) (regs : Asking r u heap) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 1149#64, u, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs
        (Refused p H fs R (d + 20) r 7#64 m)) := by
  refuse_parent now site cover all verdict fresh regs reject_failed tell_failed

set_option maxRecDepth 65536 in
/-- A block before the previous block failed. -/
theorem refuse_branch (now : Inside p H fs x R d [] r m heap)
    (site : Site p lib H P genesis I x fs a c r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 2, 72) ∈ R) (fresh : FreshState (user p) H (r 2) heap)
    (few : d + 20 ≤ acceptCost I) (regs : Asking r u heap) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 1646#64, u, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs
        (Refused p H fs R (d + 20) r 7#64 m)) := by
  refuse_parent now site cover all verdict fresh regs reject_branch tell_branch

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
