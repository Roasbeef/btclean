import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.FailedScan
import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Marks
import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.RefuseParent

/-!
  # A header on top of a failed block in `AcceptBlockHeader` of Core on RV64

  Checked claims:
  * `refuse_marks`: the function rejects the header after it has marked the entries above the
    failed block. The index holds after that.
  * `refuse_ancestor`: it marks them first, from the previous header to the failed block.
  * `accept_ancestor`: this happens only if a failed entry is on the branch of the previous
    header.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The header is rejected because of a failed ancestor. The index has another set of changed
entries. -/
def Marred (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell c : Word)
    (I : HeaderIndex) (R : List (Word × Nat)) (d : Nat) (r : Nat → Word) (m : Memory)
    (v : Nat → Word) (out : Memory) : Prop :=
  Refused p lib H cell (R ++ markParts I c) d r 7#64 m v out ∧
    ∃ t key, HeaderIndexAt p H c (I.withChanged t key) out

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {cell a c w y log : Word}
  {R : List (Word × Nat)} {d cost : Nat} {r u : Nat → Word} {m heap : Memory}
  {shows : Nat → Prop}

set_option maxRecDepth 65536 in
/-- The function rejects the header after the loop. -/
theorem refuse_marks (marked : Marked p lib H cell c I x (R ++ markParts I c) d r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 12, 72) ∈ R) (few : d + 20 ≤ cost)
    (regs : Rejecting cell r u) (u18 : u 18 = r 2 - 216#64) (u25 : u 25 = r 11 + 4#64) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 1146#64, u, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64)
        (Marred p lib H cell c I R (d + 20) r m)) := by
  obtain ⟨now, ⟨t, key, index, origin⟩, fresh⟩ := marked
  have clear := site.marked_gap (key := key) origin
  have site' := (site.less (few := d + 20) few).later now.texts.step now.same fresh index
    site.known clear
  refine (refuse_branch (R := [stackOf r, (r 12, 72)]) now.restart site' cover (by simp)
    (by simp) fresh (by omega) regs u18 u25).mono ?_
  rintro ⟨_, v, out⟩ ⟨rfl, refused⟩
  have ⟨_, _, same, since, _⟩ := refused
  refine ⟨rfl, ?_, t, key, index.since since same now.frame.host.null (List.forall_mem_cons.mpr
    ⟨fun q mem => (clear q mem).1, List.forall_mem_singleton.mpr fun q mem => (clear q mem).2.1⟩)⟩
  have done := refused.earlier now.texts.step now.same (List.forall_mem_cons.mpr
    ⟨⟨_, List.mem_append_left _ all, .refl⟩, List.forall_mem_singleton.mpr
      ⟨_, List.mem_append_left _ verdict, .refl⟩⟩)
  rwa [Nat.zero_add] at done

set_option maxRecDepth 65536 in
/-- The function has found a failed entry on the branch. It marks the entries above it and
rejects the header. -/
theorem refuse_ancestor (now : Inside p lib H cell x R d [] r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 12, 72) ∈ R) (fresh : FreshState p H (r 12) heap)
    (gap : ∀ s ∈ R, ∀ q ∈ I.parts c, Apart s q) (few : d + I.nodes.length + 20 ≤ cost)
    (mem : y ∈ I.nodes) (on : w ∈ (I.branch y).map Prod.fst) (regs : Regs cell c r u)
    (u20 : u 20 = y + 40#64) (u25 : u 25 = r 11 + 4#64) (u27 : u 27 = w) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 1094#64, u, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64)
        (Marred p lib H cell c I R (d + I.nodes.length + 20) r m)) := by
  have ⟨u2, u8, u9, u18, u21, u22, u23, u24, kept⟩ := regs
  have stack := site.stack
  have short := site.index.low y mem
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code' 1112 1146
  refine leads_pause (known := fun h1 => Changes [spare r] heap h1 ∧
    readLE h1 (r 2 - 528#64) 8 = y + 40#64) ⟨by region, by rv_fact⟩ ?_
  rintro h1 ⟨stores, place⟩
  obtain ⟨_, now, stay⟩ := now.args site all stores
  have fresh := now.fresh site fresh stay
  have marked : Marked p lib H cell c I x (R ++ markParts I c) d r m h1 :=
    ⟨now.widen fun q mem => ⟨q, List.mem_append_left _ mem, .refl⟩,
      ⟨I.changed, I.changedKey, now.index site gap, fun _ mem => .inl mem⟩, fresh⟩
  refine leads_branch (fun same => ?_) fun above => ?_
  · exact refuse_marks (marked.less (by omega)) site cover all verdict (by omega)
      ⟨by rv_fact, by rv_fact, by rv_keeps, by rv_fact⟩ (by rv_fact) (by rv_fact)
  · have code' := now.frame.code.index .acceptBlockHeader
    rv_run code' 1112
    have size : (I.branch y).length = (I.below y).length + 1 := rfl
    refine from_there (mark_entries (es := I.branch y) (w := w) (d := d) (heap := h1) site
      cover.index (List.mem_append_left _ all) (fun q inside => List.mem_append_right _ inside)
        (site.index.entries y mem) (List.forall_mem_cons.mpr ⟨⟨y, mem, rfl⟩,
          site.index.closed y mem⟩) on above (by omega) marked ⟨by rv_fact, by rv_fact,
            by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
              by rv_keeps⟩ (by rv_fact; rfl) place) ?_
    rintro v h2 ⟨regs, marked⟩
    exact refuse_marks (marked.less (by omega)) site cover all verdict (by omega)
      ⟨regs.u2, regs.u24, regs.kept, regs.u9⟩ regs.u18 regs.u25

set_option maxRecDepth 65536 in
/-- The function looks for a failed ancestor. If there is one, it marks the entries above it and
rejects the header. -/
theorem accept_ancestor (now : Inside p lib H cell x R d [] r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 12, 72) ∈ R) (fresh : FreshState p H (r 12) heap)
    (gap : ∀ s ∈ R, ∀ q ∈ I.parts c, Apart s q) (few : d + I.nodes.length + 20 ≤ cost)
    (mem : y ∈ I.nodes) (regs : Regs cell c r u) (u19 : u 19 = y) (u20 : u 20 = y + 40#64)
    (u25 : u 25 = r 11 + 4#64) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 1010#64, u, heap⟩ fun s =>
      Reached (coreRV64AcceptBlockHeaderBase + 208#64) (fun v out => Regs cell c r v ∧
        Inside p lib H cell x R d [] r m out ∧ FreshState p H (r 12) out) s ∨
      ∃ n ∈ I.failed.list, ∃ e ∈ I.branch y, e.1 = I.failedKey n ∧
        Reached (coreRV64AcceptBlockHeaderBase + 152#64)
          (Marred p lib H cell c I R (d + I.nodes.length + 20) r m) s := by
  have index := now.index site gap
  have ⟨u2, u8, u9, u18, u21, u22, u23, u24, kept⟩ := regs
  have stack := site.stack
  have own := index.status y mem
  have first : readLE heap (c + 3288#64) 8 = I.failed.list.headD (c + 3272#64) := by
    have := index.failed.tree.first
    rwa [BitVec.add_assoc] at this
  have object := index.failed.object
  have code' := now.frame.code.index .acceptBlockHeader
  let post : State → Prop := fun s =>
    Reached (coreRV64AcceptBlockHeaderBase + 208#64) (fun v out => Regs cell c r v ∧
      Inside p lib H cell x R d [] r m out ∧ FreshState p H (r 12) out) s ∨
    ∃ n ∈ I.failed.list, ∃ e ∈ I.branch y, e.1 = I.failedKey n ∧
      Reached (coreRV64AcceptBlockHeaderBase + 152#64)
        (Marred p lib H cell c I R (d + I.nodes.length + 20) r m) s
  have search (v : Nat → Word) (regs : Regs cell c r v) (v20 : v 20 = y + 40#64)
      (v25 : v 25 = r 11 + 4#64) :
      Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 1028#64, v, heap⟩ post := by
    obtain ⟨v2, v8, v9, v18, v21, v22, v23, v24, kept⟩ := regs
    rv_run code' 208 1064
    rcases empty : I.failed.list with _ | ⟨n, ys⟩
    · rw [List.headD_nil, ite_eq_left rfl]
      rv_run code' 208
      exact .done (.inl ⟨rfl, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_fact, by rv_fact, by rv_fact, by dsimp only; rv_keeps⟩, now, fresh⟩)
    · have other : n ≠ c + 3272#64 := by
        have := index.failed.nodup
        rw [empty] at this
        exact fun same => (List.nodup_cons.mp this).1 (by simp [same])
      rw [List.headD_cons, ite_eq_right other]
      refine (scan_failed (xs := []) (ys := ys) (n := n) now site all gap mem empty (by simp) fresh
        ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
          by rv_fact, by rv_keeps⟩ (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)).bind ?_
      rintro ⟨_, w, out⟩ (⟨_, rfl, regs, now, fresh⟩ |
        ⟨n', inside, e, on, named, rfl, regs, w20, w25, w27, now, fresh⟩)
      · exact .done (.inl ⟨rfl, regs, now, fresh⟩)
      · exact (refuse_ancestor now site cover all verdict fresh gap few mem
          (named ▸ List.mem_map_of_mem on) regs w20 w25 w27).mono fun s done =>
            .inr ⟨n', inside, e, on, named, done⟩
  rv_run code' 208 1028
  refine leads_branch (fun good => ?_) fun bad => ?_
  · rv_run code' 208 1028
    refine leads_branch (fun valid => ?_) fun low => ?_
    · exact .done (.inl ⟨rfl, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_fact, by rv_fact, by rv_fact, by dsimp only; rv_keeps⟩, now, fresh⟩)
    · refine search _ ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_fact, by rv_fact, by rv_keeps⟩ (by rv_fact) (by rv_fact)
  · refine search _ ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_keeps⟩ (by rv_fact) (by rv_fact)

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
