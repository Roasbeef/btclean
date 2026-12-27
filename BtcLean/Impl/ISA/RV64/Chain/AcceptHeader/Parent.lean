import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.RefuseParent
import BtcLean.Impl.ISA.RV64.Chain.HeaderFind

/-!
  # The previous header in `AcceptBlockHeader` of Core on RV64

  Checked claims:
  * `accept_parent`: a header is rejected if the index does not have the previous header, or if
    the block of the previous header has failed.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {cell a c log y : Word}
  {R : List (Word × Nat)} {d cost : Nat} {r u : Nat → Word} {m heap : Memory} {shows : Nat → Prop}

set_option maxRecDepth 65536 in
/-- The function looks for the entry of the previous header. -/
theorem accept_parent (now : Inside p lib H cell x R d [] r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 12, 72) ∈ R) (fresh : FreshState p H (r 12) heap)
    (gap : ∀ s ∈ R, ∀ q ∈ I.parts c, Apart s q) (few : d + 20 ≤ cost)
    (regs : Regs cell c r u) (u20 : u 20 = c + 2528#64) (u26 : u 26 = 4096#64) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 950#64, u, heap⟩ fun s =>
      (∃ y ∈ I.nodes, I.name y = x.prevBlockHash ∧ readLE m (y + 128#64) 4 &&& 96#64 = 0#64 ∧
        Reached (coreRV64AcceptBlockHeaderBase + 984#64) (fun v out => Regs cell c r v ∧
          v 10 = y ∧ v 19 = y ∧ v 25 = r 11 + 4#64 ∧ v 26 = 4096#64 ∧
            Inside p lib H cell x R d [] r m out ∧ FreshState p H (r 12) out) s) ∨
      ¬I.Has x.prevBlockHash ∧ Reached (coreRV64AcceptBlockHeaderBase + 152#64)
        (Refused p lib H cell R (d + 20) r 6#64 m) s ∨
      ∃ y ∈ I.nodes, I.name y = x.prevBlockHash ∧ readLE m (y + 128#64) 4 &&& 96#64 ≠ 0#64 ∧
        Reached (coreRV64AcceptBlockHeaderBase + 152#64)
          (Refused p lib H cell R (d + 20) r 7#64 m) s := by
  have ⟨u2, u8, u9, u18, u21, u22, u23, u24, kept⟩ := regs
  have stack := site.stack
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := now.frame.host
  have code := now.frame.code
  have index := now.index site gap
  have clear (q : Word × Nat) (mem : q ∈ I.parts c) : Apart (stackOf r) q :=
    (site.indexGap q mem).1
  have table := index.table
  have code' := code.index .acceptBlockHeader
  have header := site.header.frozen now.same
  have ⟨shown, headerFixed⟩ := header.object
  have taken := now.under site
  rv_run code'
  rv_call (leads_headerFind (h := c + 2528#64) (b := I.array) (n := I.buckets) (ks := I.nodes)
    (name := I.name) (k := x.prevBlockHash) (cell := cell) now.frame.host code.index
    cover.index.compare (table := table)
    (gap := fun q mem => (clear q (I.table_part mem)).mono (by rv_side))
    (stackTaken := taken_part taken (by rv_side)) (r10 := by rv_fact)
    (key := by simp only [↓readPut]; exact u23 ▸ header.previous)) with q out changes found
  have step : Since H [] [deep r] 0 heap out := (Since.changes changes (by
    simpa using taken_part taken (by region))).parts (by simpa using by region)
  have now : Inside p lib H cell x R d [] r m out := now.quiet site all step
    (changes_frozen changes (by simpa using by region))
  have fresh := now.fresh site fresh (step.copy fresh.taken (by
    simpa using site.stateGap.mono (by region)))
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code'
  refine leads_branch (fun zero => ?_) fun some => ?_
  · rw [zero] at found
    rcases found with ⟨_, absent⟩ | ⟨mem, _⟩
    · refine (refuse_missing now site cover all verdict fresh few
        ⟨by rv_fact, by rv_fact, by rv_keeps, by rv_fact⟩ (by rv_fact) (by rv_fact)).mono ?_
      exact fun s done => .inr (.inl ⟨absent, done⟩)
    · have shown := (table.nodes _ mem).shown
      exact absurd rfl (now.frame.host.live (a := 0#64) (by region))
  · obtain ⟨zero, _⟩ | ⟨mem, name⟩ := found
    · exact absurd zero some
    have own := site.index.status _ mem
    have node : Copy m out (q 10) (q 10) 200 := now.texts.step.copy
      (site.index.table.live _ mem) fun s inside => gap s inside _
        (I.table_part (by simp [tableParts, mem]))
    have value : readLE out (q 10 + 128#64) 4 = readLE m (q 10 + 128#64) 4 := by rv_fact
    have flags : ∀ v : Word, BitVec.signExtend 64 (v.setWidth 32) &&& 96#64 = v &&& 96#64 :=
      fun v => status_flags v (by decide)
    rv_run code' 984
    rw [flags]
    refine leads_branch (fun good => ?_) fun bad => ?_
    · refine .done (.inl ⟨q 10, mem, name, good, rfl, ?_, by rv_fact, by rv_fact, by rv_fact,
        by rv_fact, now, fresh⟩)
      constructor
      case kept => dsimp only; rv_keeps
      all_goals rv_fact
    · refine (refuse_failed now site cover all verdict fresh few
        ⟨by rv_fact, by rv_fact, by rv_keeps, by rv_fact⟩ (by rv_fact) (by rv_fact)).mono ?_
      exact fun s done => .inr (.inr ⟨q 10, mem, name, bad, done⟩)

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
