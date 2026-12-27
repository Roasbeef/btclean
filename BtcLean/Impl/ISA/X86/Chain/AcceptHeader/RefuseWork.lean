import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Ready
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.RefuseParent

/-!
  # The rejection of a chain without enough work in `AcceptBlockHeader` of Core on x86-64

  Checked claims:
  * `refuse_work`: with or without a message, the function returns false and the state is
    rejected.
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain hiding Source Handed Host
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {fs a c log : Word}
  {R : List (Word × Nat)} {d cost : Nat} {r u : Nat → Word} {m heap : Memory}
  {shows : Nat → Prop} {g : Flags}

set_option maxRecDepth 65536 in
/-- Nobody checked the work of the chain of the header. -/
theorem refuse_work (now : Inside p H fs x R d [] r m heap)
    (site : Site p (user p) lib H P genesis I x fs a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 2, 72) ∈ R) (fresh : FreshState (user p) H (r 2) heap)
    (few : d + 20 ≤ cost) (regs : Ready c r u heap) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 253#64, u, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs
        (Refused p H fs R (d + 20) r 10#64 m)) := by
  obtain ⟨u4, u5, _, _, _, u14, df, s2, _⟩ := regs
  have stack := site.stack
  have ⟨guard, guardFixed, keep, bytes, null⟩ := site.host
  simp only [subLiteral] at s2
  have code' := now.frame.code.index .acceptBlockHeader
  x_ask_log now site cover all s2 code' out1 stay
  have fresh := now.fresh site fresh stay
  x_run code'
  refine leads_branch (fun _ => ?_) fun _ => ?_
  · exact reject_work (now.less (e := d + 16) (by omega)) site cover all verdict fresh (by omega)
      ⟨⟨by x_fact, by x_fact, by x_fact⟩, by x_fact, by simpa only [subLiteral] using s2⟩
  x_run code'
  x_heap (now.hashText site cover all (few := by omega) (b := r 4 - 104#64) (slot := .inl rfl)
    (free := by simp) (w7 := by x_fact)) with q3 out3 same3 keeps3
    ⟨stay3, locals3, t, t1, small, next⟩
  have now := next same3
  have fresh := now.fresh site fresh stay3
  have s2 := state_kept locals3 s2
  have code' := now.frame.code.index .acceptBlockHeader
  x_run code'
  x_heap (now.tellNamed site cover all (few := by omega) (mem := .head _) (small := small)
    (at_ := t1) (w4 := by x_fact) (names := ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩)
    (format := .inr (by x_fact))) with q4 out4 same4 keeps4 ⟨next4, stay4, locals4⟩
  have now := next4 same4
  have fresh := now.fresh site fresh stay4
  have s2 := state_kept locals4 s2
  have code' := now.frame.code.index .acceptBlockHeader
  x_run code'
  x_heap (now.drop (us := []) site cover all (at_ := t1) (w4 := by x_fact)) with q5 out5 same5
    keeps5 ⟨next5, stay5, locals5⟩
  have now := next5 same5
  have fresh := now.fresh site fresh stay5
  have s2 := state_kept locals5 s2
  have code' := now.frame.code.index .acceptBlockHeader
  x_run code' 288
  exact reject_work (now.less (e := d + 16) (by omega)) site cover all verdict fresh (by omega)
    ⟨⟨by x_fact, by x_fact, by x_fact⟩, by x_fact, by simpa only [subLiteral] using s2⟩

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
