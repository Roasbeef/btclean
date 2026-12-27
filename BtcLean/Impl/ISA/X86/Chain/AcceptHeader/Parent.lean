import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.RefuseParent
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Regs
import BtcLean.Impl.ISA.X86.Chain.HeaderFind

/-!
  # The previous header in `AcceptBlockHeader` of Core on x86-64

  Checked claims:
  * `search`: the call of the search in the table of all headers.
  * `accept_parent`: a header is rejected if the index does not have the previous header, or if
    the block of the previous header has failed.
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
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

/-- The function has found the previous header in the node `y`, which RAX has. -/
def Linking (p : Permissions) (H : Heap (UserData p)) (fs : Word) (x : BlockHeader) (c y : Word)
    (R : List (Word × Nat)) (d : Nat) (r : Nat → Word) (m : Memory) (v : Nat → Word)
    (out : Memory) : Prop :=
  Regs c r v out ∧ v 0 = y ∧ readLE out (r 4 - 232#64) 8 = r 6 + 4#64 ∧
    Inside p H fs x R d [] r m out ∧ FreshState (user p) H (r 2) out

/-- The call of the search. -/
private theorem search (now : Inside p H fs x R d [] r m heap)
    (site : Site p lib H P genesis I x fs a c r m) (all : stackOf r ∈ R)
    (fresh : FreshState (user p) H (r 2) heap) (gap : ∀ s ∈ R, ∀ q ∈ I.parts c, Apart s q)
    (regs : Regs c r u heap) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 1104#64, u, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 1127#64) fs fun v out =>
        Found I.nodes I.name x.prevBlockHash (v 0) ∧ Linking p H fs x c (v 0) R d r m v out) := by
  have ⟨u4, u5, u3, u12, u13, u14, u15, df, s2, s8⟩ := regs
  have stack := site.stack
  have ⟨guard, guardFixed, keep, bytes, null⟩ := site.host
  have code' := now.frame.code.index .acceptBlockHeader
  simp only [subLiteral] at s2 s8
  x_run code'
  refine leads_pause (known := fun out => ∃ mid, Changes [(r 4 - 232#64, 64)] heap mid ∧
    Changes [(r 4 - 240#64, 8)] mid out ∧ readLE mid (r 4 - 232#64) 8 = r 6 + 4#64 ∧
    readLE mid (r 4 - 192#64) 8 = r 2 ∧
    readLE mid (r 4 - 200#64) 1 = ((r 8).setWidth 8).setWidth 64 ∧
    readLE out (r 4 - 240#64) 8 = 4208983#64)
    ⟨storeLE 8 heap (r 4 + 18446744073709551384#64) (r 6 + 4#64), by region, ?_, by x_fact,
      by x_fact, by x_fact, by x_fact⟩ ?_
  · generalize storeLE 8 heap (r 4 + 18446744073709551384#64) (r 6 + 4#64) = mid
    region
  clear code'
  rintro old ⟨mid, stores, push, s1, s2, s8, back⟩
  obtain ⟨_, now, stay⟩ := now.stored site all stores
  have fresh := now.fresh site fresh stay
  obtain ⟨now, stay, locals⟩ := now.pushed site all (changes_parts push (by
    simpa using by region))
  have fresh := now.fresh site fresh stay
  simp only [subLiteral] at s1 s2 s8 back locals
  have s1 := parent_kept locals s1
  have s2 := state_kept locals s2
  have s8 : readLE old (r 4 + 18446744073709551416#64) 1 = ((r 8).setWidth 8).setWidth 64 := by
    x_fact
  have code := now.frame.code
  have index := now.index site gap
  have table := index.table
  have apart (q : Word × Nat) (mem : q ∈ I.parts c) : Apart (stackOf r) q := gap _ all q mem
  have header := site.header.frozen now.same
  have ⟨shown, headerFixed⟩ := header.object.user
  have before := site.stateGap
  have late : H.Owned old (r 4 + 18446744073709551376#64 - 56#64) 56 :=
    taken_part (now.under site) (by region)
  x_call (leads_headerFind site.host code.index (h := c + 2528#64) (b := I.array)
    (n := I.buckets) (ks := I.nodes) (name := I.name) (k := x.prevBlockHash) (table := table)
    (gap := fun q mem => (apart q (I.table_part mem)).mono (by x_side))
    (key := by simp only [↓readPut]; exact header.previous)
    (stackTaken := by simp only [↓readPut]; exact late))
    with q out changes found
  have s1 : readLE out (r 4 + 18446744073709551384#64) 8 = r 6 + 4#64 := by x_fact
  have s2 : readLE out (r 4 + 18446744073709551424#64) 8 = r 2 := by x_fact
  have s8 : readLE out (r 4 + 18446744073709551416#64) 1 = ((r 8).setWidth 8).setWidth 64 := by
    x_fact
  obtain ⟨now, stay, _⟩ := now.pushed site all (changes_parts changes (by
    simpa using by region))
  have fresh := now.fresh site fresh stay
  refine reached ⟨found, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, ?_, now, fresh⟩
  all_goals x_fact

/-- The outcomes of the search. -/
def ParentOutcome (p : Permissions) (H : Heap (UserData p)) (fs : Word) (I : HeaderIndex)
    (x : BlockHeader) (c : Word) (R : List (Word × Nat)) (d : Nat) (r : Nat → Word) (m : Memory)
    (s : State) : Prop :=
  (∃ y ∈ I.nodes, I.name y = x.prevBlockHash ∧ readLE m (y + 128#64) 4 &&& 96#64 = 0#64 ∧
    Reached (coreAMD64AcceptBlockHeaderBase + 1376#64) fs (Linking p H fs x c y R d r m) s) ∨
  ¬I.Has x.prevBlockHash ∧ Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs
    (Refused p H fs R (d + 20) r 6#64 m) s ∨
  ∃ y ∈ I.nodes, I.name y = x.prevBlockHash ∧ readLE m (y + 128#64) 4 &&& 96#64 ≠ 0#64 ∧
    Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs
      (Refused p H fs R (d + 20) r 7#64 m) s

set_option maxRecDepth 65536 in
/-- The function looks for the entry of the previous header. -/
theorem accept_parent (now : Inside p H fs x R d [] r m heap)
    (site : Site p lib H P genesis I x fs a c r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 2, 72) ∈ R) (fresh : FreshState (user p) H (r 2) heap)
    (gap : ∀ s ∈ R, ∀ q ∈ I.parts c, Apart s q) (few : d + 20 ≤ acceptCost I)
    (regs : Regs c r u heap) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 1104#64, u, g, heap, fs⟩
      (ParentOutcome p H fs I x c R d r m) := by
  refine from_there (search now site all fresh gap regs) ?_
  rintro q f out ⟨found, regs, _, s1, now, fresh⟩
  have ⟨u4, u5, u3, u12, u13, u14, u15, df, s2, s8⟩ := regs
  have stack := site.stack
  have ⟨guard, guardFixed, keep, bytes, null⟩ := site.host
  have table := site.index.table
  have code' := now.frame.code.index .acceptBlockHeader
  x_run code' 1840
  refine leads_branch (fun zero => ?_) fun some => ?_
  · rw [zero] at found
    rcases found with ⟨_, absent⟩ | ⟨mem, _⟩
    · refine (refuse_missing now site cover all verdict fresh few
        ⟨⟨by x_fact, by x_fact, by x_fact⟩, by x_fact, by x_fact, by x_fact⟩).mono ?_
      exact fun s done => .inr (.inl ⟨absent, done⟩)
    · exact absurd ((table.nodes _ mem).shown.read.2 0 (by decide)).2 null
  · obtain ⟨zero, _⟩ | ⟨mem, name⟩ := found
    · exact absurd zero some
    have own : Owned (reads p) (writes p) 4 (q 0 + 128#64, 4) := site.index.status _ mem
    have node : Copy m out (q 0) (q 0) 200 := now.texts.step.copy
      (site.index.table.live _ mem) fun s inside => gap s inside _
        (I.table_part (by simp [tableParts, mem]))
    x_run code' 1376 1149
    refine leads_branch (fun good => ?_) fun bad => ?_
    · have good := (status_byte m _ (by decide)).mp good
      refine .done (.inl ⟨q 0, mem, name, good, rfl, rfl,
        regs, rfl, s1, now, fresh⟩)
    · have bad := mt (status_byte m _ (by decide)).mpr bad
      refine (refuse_failed now site cover all verdict fresh few
        ⟨⟨by x_fact, by x_fact, by x_fact⟩, by x_fact, by x_fact, by x_fact⟩).mono ?_
      exact fun s done => .inr (.inr ⟨q 0, mem, name, bad, done⟩)

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
