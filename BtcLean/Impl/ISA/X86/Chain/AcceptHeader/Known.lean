import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.AskLog
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Invalid
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Regs

/-!
  # A known header in `AcceptBlockHeader` of Core on x86-64

  Checked claims:
  * `accept_known`: the function returns the entry of a header that the index has. It returns
    true only if the block has not failed.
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
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {fs a c log y : Word}
  {R : List (Word × Nat)} {d : Nat} {r u : Nat → Word} {m heap : Memory}
  {shows : Nat → Prop} {g : Flags}

set_option maxRecDepth 65536 in
/-- The message for a known header that failed. -/
private theorem known_failed (now : Inside p H fs x R d [] r m heap)
    (site : Site p lib H P genesis I x fs a c r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 2, 72) ∈ R) (fresh : FreshState (user p) H (r 2) heap)
    (few : d + 20 ≤ acceptCost I) (regs : Regs c r u heap) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 576#64, u, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs
        (Refused p H fs R (d + 20) r 3#64 m)) := by
  obtain ⟨u4, u5, u3, u12, u13, u14, u15, df, s2, s8⟩ := regs
  have stack := site.stack
  have ⟨guard, guardFixed, keep, bytes, null⟩ := site.host
  simp only [subLiteral] at s2
  have code' := now.frame.code.index .acceptBlockHeader
  ask_log now site cover all s2 code' out1 stay
  have fresh := now.fresh site fresh stay
  x_run code'
  refine leads_branch (fun _ => ?_) fun _ => ?_
  · exact reject_known (now.less (e := d + 16) (by omega)) site cover all verdict fresh (by omega)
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
    (format := .inl (by x_fact))) with q4 out4 same4 keeps4 ⟨next4, stay4, locals4⟩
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
  exact reject_known (now.less (e := d + 16) (by omega)) site cover all verdict fresh (by omega)
    ⟨⟨by x_fact, by x_fact, by x_fact⟩, by x_fact, by simpa only [subLiteral] using s2⟩

/-- The function returns true and has given the caller the entry `z`. Since the memory `m` at
the start only the ranges `R` and new blocks have changed. -/
def Accepted (p : Permissions) (H : Heap (UserData p)) (fs : Word) (R : List (Word × Nat))
    (d : Nat) (r : Nat → Word) (z : Word) (m : Memory) (v : Nat → Word) (heap : Memory) : Prop :=
  v 0 = 1#64 ∧ Rest r v ∧ Frame p fs r m heap ∧ Frozen (user p) m heap ∧ Since H [] R d m heap ∧
    (r 1 ≠ 0#64 → readLE heap (r 1) 8 = z)

set_option maxRecDepth 65536 in
/-- The status decides. -/
private theorem known_status (now : Inside p H fs x R d [] r m heap)
    (site : Site p lib H P genesis I x fs a c r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 2, 72) ∈ R) (fresh : FreshState (user p) H (r 2) heap)
    (few : d + 20 ≤ acceptCost I) (regs : Regs c r u heap) (mem : y ∈ I.nodes) (u2 : u 2 = y)
    (value : readLE heap (y + 128#64) 4 = readLE m (y + 128#64) 4)
    (given : r 1 ≠ 0#64 → readLE heap (r 1) 8 = y + 40#64) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 180#64, u, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs fun v out =>
        readLE m (y + 128#64) 4 &&& 96#64 = 0#64 ∧
            Accepted p H fs R (d + 20) r (y + 40#64) m v out ∨
          readLE m (y + 128#64) 4 &&& 96#64 ≠ 0#64 ∧
            Refused p H fs R (d + 20) r 3#64 m v out) := by
  have ⟨u4, u5, u3, u12, u13, u14, u15, df, s2, s8⟩ := regs
  have ⟨guard, guardFixed, keep, bytes, null⟩ := site.host
  have own : Owned (reads p) (writes p) 4 (y + 128#64, 4) := site.index.status y mem
  have code' := now.frame.code.index .acceptBlockHeader
  x_run code'
  refine leads_branch (fun good => ?_) fun bad => ?_
  · x_run code' 198
    refine reached (.inl ⟨value ▸ (status_byte _ _ (by decide)).mp good, by x_fact,
      ⟨by x_fact, by x_fact, by x_fact⟩, now.frame, now.same,
      now.texts.step.less (by omega), given⟩)
  · refine (known_failed now site cover all verdict fresh few
      ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
        by x_fact, s2, s8⟩).mono ?_
    rintro s ⟨pc, base, done⟩
    exact ⟨pc, base, .inr ⟨fun good => bad ((status_byte _ _ (by decide)).mpr (value ▸ good)),
      done⟩⟩

set_option maxRecDepth 65536 in
/-- The function returns the entry of a known header, unless its block has failed. -/
theorem accept_known (now : Inside p H fs x R d [] r m heap)
    (site : Site p lib H P genesis I x fs a c r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 2, 72) ∈ R) (place : r 1 ≠ 0#64 → (r 1, 8) ∈ R)
    (fresh : FreshState (user p) H (r 2) heap) (few : d + 20 ≤ acceptCost I)
    (regs : Regs c r u heap) (mem : y ∈ I.nodes) (u2 : u 2 = y) (node : Copy m heap y y 200) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 167#64, u, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs fun v out =>
        readLE m (y + 128#64) 4 &&& 96#64 = 0#64 ∧
            Accepted p H fs R (d + 20) r (y + 40#64) m v out ∨
          readLE m (y + 128#64) 4 &&& 96#64 ≠ 0#64 ∧
            Refused p H fs R (d + 20) r 3#64 m v out) := by
  have ⟨u4, u5, u3, u12, u13, u14, u15, df, s2, s8⟩ := regs
  have ⟨guard, guardFixed, keep, bytes, null⟩ := site.host
  have own : Owned (reads p) (writes p) 4 (y + 128#64, 4) := site.index.status y mem
  have value : readLE heap (y + 128#64) 4 = readLE m (y + 128#64) 4 := by x_fact
  have code' := now.frame.code.index .acceptBlockHeader
  x_run code' 180
  refine leads_branch (fun none => ?_) fun some => ?_
  · exact known_status now site cover all verdict fresh few regs mem u2 value
      fun some => absurd none some
  · obtain ⟨own', _, _, _⟩ := site.place some
    have gap := (site.indexGap (y, 200) (I.table_part (by simp [tableParts, mem]))).2.2 some
    x_run code' 180
    refine leads_pause (known := fun out => Changes [(r 1, 8)] heap out ∧
      readLE out (r 1) 8 = y + 40#64) ⟨by region, by x_fact⟩ ?_
    rintro out ⟨stores, given⟩
    obtain ⟨_, now, stay, locals⟩ := now.placed site some (place some) stores
    exact known_status now site cover all verdict (now.fresh site fresh stay) few
      ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
        by x_fact, by x_fact, by x_fact⟩ mem (by x_fact) (by x_fact) fun _ => given

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
