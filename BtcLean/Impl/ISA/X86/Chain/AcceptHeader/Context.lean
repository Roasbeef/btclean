import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.HeaderChecks
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.JudgedLog
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Parent
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Ready

/-!
  # The checks in the context of the previous block in `AcceptBlockHeader` of Core on x86-64

  Checked claims:
  * `accept_context`: a header that breaks a rule in the context of the previous block is
    rejected.
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain hiding Source Handed Host
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {fs a c log y : Word}
  {R : List (Word × Nat)} {d cost : Nat} {r u : Nat → Word} {m heap : Memory}
  {shows : Nat → Prop} {g : Flags}

/-- The header passed the checks on top of the node `y`. The function has the entry of the node
in R9 and R15. -/
def Extending (p : Permissions) (H : Heap (UserData p)) (fs : Word) (x : BlockHeader) (c y : Word)
    (R : List (Word × Nat)) (d : Nat) (r : Nat → Word) (m : Memory) (v : Nat → Word)
    (out : Memory) : Prop :=
  Ready c r v out ∧ v 9 = y ∧ v 15 = y + 40#64 ∧ readLE out (r 4 - 232#64) 8 = r 6 + 4#64 ∧
    Inside p H fs x R d [] r m out ∧ FreshState (user p) H (r 2) out

/-- The outcomes of the checks. -/
def ContextResult (p : Permissions) (H : Heap (UserData p)) (P : HeaderChainParams) (fs : Word)
    (I : HeaderIndex) (shows : Nat → Prop) (x : BlockHeader) (c y : Word)
    (R : List (Word × Nat)) (d : Nat) (r : Nat → Word) (m : Memory) (s : State) : Prop :=
  ContextRules P ((I.branch y).headers) x ∧ (∃ now, shows now ∧ futureTimeRule.Holds (now, x)) ∧
      Reached (coreAMD64AcceptBlockHeaderBase + 1430#64) fs
        (Extending p H fs x c y R (d + 10) r m) s ∨
    ¬ContextRules P ((I.branch y).headers) x ∧
      Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs (Refused p H fs R (d + 30) r 4#64 m) s ∨
    (∃ now, shows now ∧ ¬futureTimeRule.Holds (now, x)) ∧
      Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs (Refused p H fs R (d + 30) r 8#64 m) s

set_option maxRecDepth 65536 in
/-- The function checks the header in the context of the previous block. -/
theorem accept_context (site : Site p (user p) lib H P genesis I x fs a c cost r m)
    (cover : Cover p lib H shows log c) (all : stackOf r ∈ R) (verdict : (r 2, 72) ∈ R)
    (gap : ∀ s ∈ R, ∀ q ∈ I.parts c, Apart s q) (few : d + 30 ≤ cost)
    (mem : y ∈ I.nodes) (small : I.nodes.length < 2 ^ 31)
    (found : Linking p H fs x c y R d r m u heap) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 1376#64, u, g, heap, fs⟩
      (ContextResult p H P fs I shows x c y R d r m) := by
  obtain ⟨⟨u4, u5, u3, u12, u13, u14, u15, df, s2, s8⟩, u0, s1, now, fresh⟩ := found
  have stack := site.stack
  have ⟨guard, guardFixed, keep, bytes, null⟩ := site.host
  have code' := now.frame.code.index .acceptBlockHeader
  simp only [subLiteral] at s1 s2 s8
  x_run code'
  refine leads_pause (known := fun out => ∃ mid, Changes [(r 4 - 232#64, 64)] heap mid ∧
    Changes [(r 4 - 240#64, 8)] mid out ∧ readLE mid (r 4 - 232#64) 8 = r 6 + 4#64 ∧
    readLE mid (r 4 - 208#64) 8 = y ∧ readLE mid (r 4 - 192#64) 8 = r 2 ∧
    readLE mid (r 4 - 200#64) 1 = ((r 8).setWidth 8).setWidth 64 ∧
    readLE out (r 4 - 240#64) 8 = 4209271#64)
    ⟨storeLE 8 heap (r 4 + 18446744073709551408#64) y, by region, ?_, by x_fact, by x_fact,
      by x_fact, by x_fact, by x_fact⟩ ?_
  · generalize storeLE 8 heap (r 4 + 18446744073709551408#64) y = mid
    region
  clear code'
  rintro old ⟨mid, stores, push, s1, s3, s2, s8, back⟩
  obtain ⟨_, now, stay⟩ := now.stored site all stores
  have fresh := now.fresh site fresh stay
  simp only [subLiteral] at s1 s2 s3 s8 back
  have code' := (now.pushed site all (changes_parts push (by
    simpa using by region))).1.frame.code.index .acceptBlockHeader
  x_heap (now.context (y := y) site cover all verdict fresh (push := changes_parts push (by
    simpa using by region)) (w4 := by x_fact) (w7 := by x_fact) (w6 := by x_fact)
    (few := by omega) (mem := mem) (small := small) (apart := gap) (w1 := by x_fact)
    (w8 := by x_fact))
    with q out same keeps answer
  obtain ⟨locals, answer⟩ := answer same
  have s1 := parent_kept locals s1
  have s2 := state_kept locals s2
  have s3 : readLE out (r 4 + 18446744073709551408#64) 8 = y := by x_fact
  have s8 : readLE out (r 4 + 18446744073709551416#64) 1 = ((r 8).setWidth 8).setWidth 64 := by
    x_fact
  x_run code' 1430 2030
  rcases answer with ⟨yes, ⟨now, fresh⟩, rules, early⟩ | ⟨no, ⟨s, v, judged⟩, bad⟩ |
    ⟨no, ⟨s, v, judged⟩, late⟩
  · refine leads_branch (fun zero => ?_) fun _ => ?_
    · simp [yes] at zero
    · refine .done (.inl ⟨rules, early, rfl, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
        now, fresh⟩)
      all_goals x_fact
  · refine leads_branch (fun _ => ?_) fun some => absurd (by simp [no]) some
    refine (judged_second judged site cover all (by omega) (by x_fact) (by x_fact) (by x_fact)
      (by x_fact) (by simpa only [subLiteral] using s2)).mono fun s done => .inr (.inl ⟨bad, done⟩)
  · refine leads_branch (fun _ => ?_) fun some => absurd (by simp [no]) some
    refine (judged_second judged site cover all (by omega) (by x_fact) (by x_fact) (by x_fact)
      (by x_fact) (by simpa only [subLiteral] using s2)).mono fun s done => .inr (.inr ⟨late, done⟩)

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
