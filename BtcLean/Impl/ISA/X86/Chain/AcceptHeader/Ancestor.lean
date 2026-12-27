import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.FailedScan
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Marks
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.RefuseParent

/-!
  # A header on top of a failed block in `AcceptBlockHeader` of Core on x86-64

  Checked claims:
  * `refuse_marks`: the function rejects the header after it has marked the entries above the
    failed block. The index holds after that.
  * `refuse_ancestor`: it marks them first, from the previous header to the failed block.
  * `accept_ancestor`: this happens only if a failed entry is on the branch of the previous
    header.
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain hiding Source Handed Host IndexCover
open BtcLean.Impl.ISA.RV64.Chain.AcceptHeader (markParts)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The header is rejected because of a failed ancestor. The index has another set of changed
entries. -/
def Marred (p : Permissions) (H : Heap (UserData p)) (fs c : Word) (I : HeaderIndex)
    (R : List (Word × Nat)) (d : Nat) (r : Nat → Word) (m : Memory) (v : Nat → Word)
    (out : Memory) : Prop :=
  Refused p H fs (R ++ markParts I c) d r 7#64 m v out ∧
    ∃ t key, HeaderIndexAt (user p) H c (I.withChanged t key) out

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {fs a c n y log : Word}
  {R : List (Word × Nat)} {d cost : Nat} {r u : Nat → Word} {m heap : Memory}
  {shows : Nat → Prop} {g : Flags}

set_option maxRecDepth 65536 in
/-- The function rejects the header after the loop. -/
theorem refuse_marks (marked : Marked p H fs c I x (R ++ markParts I c) d r m heap)
    (site : Site p (user p) lib H P genesis I x fs a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 2, 72) ∈ R) (few : d + 20 ≤ cost)
    (regs : Asking r u heap) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 1646#64, u, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs
        (Marred p H fs c I R (d + 20) r m)) := by
  obtain ⟨now, ⟨t, key, index, origin⟩, fresh⟩ := marked
  have clear := site.marked_gap (key := key) origin
  have site' := (site.less (few := d + 20) few).later now.texts.step now.same (by simp)
    now.frame.link fresh index site.known clear
  refine from_there (refuse_branch (R := [stackOf r, (r 2, 72)]) now.restart site' cover (by simp)
    (by simp) fresh (by omega) regs) ?_
  intro v g out refused
  have ⟨_, _, _, same, since, _⟩ := refused
  refine reached ⟨?_, t, key, index.since since same (fun zero => site.host.null zero.2)
    (List.forall_mem_cons.mpr ⟨fun q mem => (clear q mem).1.mono (.head (by decide)),
      List.forall_mem_singleton.mpr fun q mem => (clear q mem).2.1⟩)⟩
  have done := refused.earlier now.texts.step now.same now.frame.link (List.forall_mem_cons.mpr
    ⟨⟨_, List.mem_append_left _ all, .refl⟩, List.forall_mem_singleton.mpr
      ⟨_, List.mem_append_left _ verdict, .refl⟩⟩)
  rwa [Nat.zero_add] at done

section
variable (site : Site p (user p) lib H P genesis I x fs a c cost r m)
  (cover : Cover p lib H shows log c)
  (all : stackOf r ∈ R) (verdict : (r 2, 72) ∈ R)
  (gap : ∀ s ∈ R, ∀ q ∈ I.parts c, Apart s q) (few : d + I.nodes.length + 20 ≤ cost)
  (mem : y ∈ I.nodes)

include site cover all verdict gap few mem

set_option maxRecDepth 65536 in
/-- The function has found a failed entry on the branch. It marks the entries above it and
rejects the header. -/
theorem refuse_ancestor (inside : n ∈ I.failed.list)
    (on : I.failedKey n ∈ (I.branch y).map Prod.fst)
    (state : Spoiled p H fs x c y (I.failedKey n) R d r m u heap) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 1560#64, u, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs
        (Marred p H fs c I R (d + I.nodes.length + 20) r m)) := by
  obtain ⟨u1, ⟨⟨u4, u5, u3, u12, u13, u14, df, s2, _⟩, u15, s1⟩, now, fresh⟩ := state
  have stack := site.stack
  have ⟨guard, guardFixed, hold, bytes, null⟩ := site.host
  have short := site.index.low y mem
  have index := now.index site gap
  obtain ⟨w, node, key, flag⟩ := index.marked n inside
  have own : Owned (reads p) (writes p) 4 (w + 128#64, 4) := index.status _ node
  rw [key] at u1 on
  have code' := now.frame.code.index .acceptBlockHeader
  x_run code' 1570
  refine leads_branch (fun clean => absurd ((status_byte heap _ (by decide)).mp clean) flag)
    fun _ => ?_
  x_run code' 1600 1646
  refine leads_pause (known := fun e => Changes [(r 4 - 232#64, 64)] heap e ∧
    readLE e (r 4 - 232#64) 8 = r 6 + 4#64 ∧ readLE e (r 4 - 192#64) 8 = r 2 ∧
    readLE e (r 4 - 176#64) 8 = y + 40#64) ⟨by region, by x_fact, by x_fact, by x_fact⟩ ?_
  clear code' own
  rintro e ⟨stores, s1, s2, place⟩
  obtain ⟨_, now, stay⟩ := now.stored site all stores
  have fresh := now.fresh site fresh stay
  have marked : Marked p H fs c I x (R ++ markParts I c) d r m e :=
    ⟨now.widen fun q mem => ⟨q, List.mem_append_left _ mem, .refl⟩,
      ⟨I.changed, I.changedKey, now.index site gap, fun _ mem => .inl mem⟩, fresh⟩
  refine leads_branch (fun same => ?_) fun above => ?_
  · exact refuse_marks (marked.less (by omega)) site cover all verdict (by omega)
      ⟨⟨by x_fact, by x_fact, by x_fact⟩, by x_fact, s2, s1⟩
  · have code' := now.frame.code.index .acceptBlockHeader
    x_run code' 1600
    have size : (I.branch y).length = (I.below y).length + 1 := rfl
    refine from_there (mark_entries (es := I.branch y) (w := w + 40#64) (d := d) site cover.index
      (List.mem_append_left _ all) (fun q inside => List.mem_append_right _ inside)
        (chain := site.index.entries y mem) (inside := List.forall_mem_cons.mpr
          ⟨⟨y, mem, rfl⟩, site.index.closed y mem⟩) on above (by omega) marked
            ⟨⟨by x_fact, by x_fact, by x_fact⟩, by x_fact, by x_fact, by x_fact, by x_fact, s2,
              s1⟩ (by x_fact; rfl) place) ?_
    rintro v g last ⟨regs, marked⟩
    exact refuse_marks (marked.less (by omega)) site cover all verdict (by omega)
      ⟨regs.rest, regs.u14, regs.state, regs.parent⟩

/-- The function looks for a failed ancestor. If there is one, it marks the entries above it and
rejects the header. -/
theorem accept_ancestor (good : readLE m (y + 128#64) 4 &&& 96#64 = 0#64)
    (state : Extending p H fs x c y R d r m u heap) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 1430#64, u, g, heap, fs⟩ fun s =>
      Reached (coreAMD64AcceptBlockHeaderBase + 240#64) fs (Cleared p H fs x c y R d r m) s ∨
        ∃ n ∈ I.failed.list, ∃ e ∈ I.branch y, e.1 = I.failedKey n ∧
          Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs
            (Marred p H fs c I R (d + I.nodes.length + 20) r m) s := by
  refine (accept_scan site all gap mem good state).bind ?_
  rintro ⟨_, v, g, out, _⟩ (⟨_, clean⟩ | ⟨_, ⟨_, clean⟩ | ⟨n, inside, e, on, named, spoiled⟩⟩)
  · exact .done (.inl clean)
  · exact .done (.inl clean)
  · obtain ⟨rfl, rfl, spoiled⟩ := spoiled
    exact (refuse_ancestor site cover all verdict gap few mem inside
      (named ▸ List.mem_map_of_mem on) spoiled).mono fun s done => .inr ⟨n, inside, e, on, named,
        done⟩

end

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
