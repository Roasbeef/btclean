import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Add
import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Ancestor
import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Checked
import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Context
import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.NewHeader
import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Parent
import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Refusal
import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.RefuseWork
import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Start

/-!
  # The body of `AcceptBlockHeader` of Core on RV64

  Checked claims:
  * `accept_body`: the function comes to its epilogue with one of three results. The index has
    the header already, or the header is new and has passed all checks, or there is a reason for
    a rejection. Only the codes 3 and 10 can be for a header that the index has.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {cell a c log y : Word}
  {R : List (Word × Nat)} {d cost : Nat} {r u : Nat → Word} {m heap : Memory}
  {shows : Nat → Prop}

/-- The memory that the function may change in every case: the stack, the state and the place for
the entry. -/
abbrev ownParts (r : Nat → Word) : List (Word × Nat) :=
  stackOf r :: (r 12, 72) :: if r 13 = 0#64 then [] else [(r 13, 8)]

/-- The number of requests of the function. -/
abbrev acceptCost (I : HeaderIndex) : Nat := indexCost I + I.nodes.length + 64

/-- The three results in front of the epilogue. -/
def Ended (p : Permissions) (lib : Library) (H : Heap (Data p)) (P : HeaderChainParams)
    (genesis : Hash256) (I : HeaderIndex) (x : BlockHeader) (cell c : Word) (shows : Nat → Prop)
    (r : Nat → Word) (m : Memory) (v : Nat → Word) (out : Memory) : Prop :=
  (∃ y ∈ I.nodes, I.name y = x.hash ∧
      (x.hash = genesis ∨ readLE m (y + 128#64) 4 &&& 96#64 = 0#64) ∧
      Accepted p lib H cell (ownParts r) (acceptCost I) r (y + 40#64) m v out) ∨
    (Leaving cell r v 1#64 ∧ Frame p lib cell r out ∧ r 14 ≠ 0#64 ∧
      ∃ y, NewHeader P I x shows m y ∧ ∃ J z gone,
        Added p H c I J x y z gone (ownParts r ++ calledParts I c r) (acceptCost I) r m out) ∨
    ∃ code, Refusal P I x shows (r 14) m code ∧
      (code = 3#64 ∨ code = 10#64 ∨ ¬I.Has x.hash) ∧
      Refused p lib H cell (ownParts r ++ markParts I c) (acceptCost I) r code m v out ∧
        ∃ t key, HeaderIndexAt p H c (I.withChanged t key) out

/-- The changes are apart from the index. -/
theorem Site.ownGap (site : Site p p lib H P genesis I x cell a c cost r m) :
    ∀ s ∈ ownParts r, ∀ q ∈ I.parts c, Apart s q := by
  intro s mem q part
  obtain ⟨one, two, three⟩ := site.indexGap q part
  simp only [ownParts, List.mem_cons] at mem
  rcases mem with rfl | rfl | mem
  · exact one
  · exact two
  · split at mem
    · exact absurd mem List.not_mem_nil
    · rename_i some
      rw [List.mem_singleton.mp mem]
      exact three some

/-- A rejection that did not change the index. -/
private theorem ended_refused {code : Word} {v : Nat → Word} {out : Memory}
    (site : Site p p lib H P genesis I x cell a c (acceptCost I) r m)
    (reason : Refusal P I x shows (r 14) m code)
    (new : code = 3#64 ∨ code = 10#64 ∨ ¬I.Has x.hash) (few : d ≤ acceptCost I)
    (done : Refused p lib H cell (ownParts r) d r code m v out) :
    Ended p lib H P genesis I x cell c shows r m v out := by
  obtain ⟨leaving, frame, same, since, rejected⟩ := done
  exact .inr (.inr ⟨code, reason, new, ⟨leaving, frame, same, (since.parts fun q mem =>
    ⟨q, List.mem_append_left _ mem, .refl⟩).less few, rejected⟩, I.changed, I.changedKey,
      site.index.since since same site.host.null site.ownGap⟩)

/-- The function rejects the header if the caller did not see enough work. -/
private theorem body_work (now : Inside p lib H cell x (ownParts r) d [] r m heap)
    (site : Site p p lib H P genesis I x cell a c (acceptCost I) r m)
    (cover : Cover p lib H shows log c) (fresh : FreshState p H (r 12) heap)
    (few : d + 20 ≤ acceptCost I) (regs : Regs cell c r u)
    (next : r 14 ≠ 0#64 → Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 342#64, u, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64)
        (Ended p lib H P genesis I x cell c shows r m))) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 208#64, u, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64)
        (Ended p lib H P genesis I x cell c shows r m)) := by
  have u22 := regs.u22
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := now.frame.host
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code'
  refine leads_branch (fun yes => ?_) fun no => ?_
  · exact (refuse_work now site cover (.head _) (.tail _ (.head _)) fresh few regs).mono
      fun s ⟨pc, done⟩ => ⟨pc, ended_refused site (.total yes) (.inr (.inl rfl)) (by omega) done⟩
  · exact next no

/-- The function comes to its epilogue with one of the three results. -/
theorem accept_body (site : Site p p lib H P genesis I x cell a c (acceptCost I) r m)
    (cover : Cover p lib H shows log c) (more : I.nodes.length + 1 < 2 ^ 22) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase, r, m⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64)
        (Ended p lib H P genesis I x cell c shows r m)) := by
  have all : stackOf r ∈ ownParts r := .head _
  have verdict : (r 12, 72) ∈ ownParts r := .tail _ (.head _)
  have place (some : r 13 ≠ 0#64) : (r 13, 8) ∈ ownParts r := by simp [ownParts, some]
  have gap := site.ownGap
  have size : acceptCost I = indexCost I + I.nodes.length + 64 := rfl
  refine (accept_start site cover).bind ?_
  rintro ⟨_, u, heap⟩ ⟨now, regs, u26, u20, u25, found, which⟩
  dsimp only at now regs u26 u20 u25 found which
  have fresh : FreshState p H (r 12) heap := now.fresh site site.state
    (now.texts.step.copy site.state.taken (List.forall_mem_singleton.mpr site.stateGap))
  have node (y : Word) (mem : y ∈ I.nodes) : Copy m heap y y 200 := now.texts.step.copy
    (site.index.table.live y mem) (List.forall_mem_singleton.mpr
      (site.indexGap (y, 200) (I.table_part (by simp [tableParts, mem]))).1)
  have now := now.widen (S := ownParts r) (List.forall_mem_singleton.mpr ⟨_, all, .refl⟩)
  rcases which with ⟨rfl, first⟩ | ⟨rfl, other⟩
  · refine body_work now site cover fresh (by omega) regs fun enough => ?_
    refine (add_known now site cover all place gap (by omega) more (first ▸ site.known)
      (by omega) regs).mono ?_
    rintro s ⟨pc, y, mem, named, leaving, frame, same, since, given⟩
    exact ⟨pc, .inl ⟨y, mem, named, .inl first, leaving, frame, same, since.less (by omega),
      given⟩⟩
  -- the search for the header
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := now.frame.host
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code' 126 672
  rcases found with ⟨u19, new⟩ | ⟨mem, named⟩
  rotate_left
  · have object := (site.index.table.nodes _ mem).shown
    have live : u 19 ≠ 0#64 := now.frame.host.live (a := u 19) (by region)
    rw [ite_eq_right live]
    refine (accept_known now site cover all verdict place fresh (by omega) regs mem rfl
      (node _ mem)).mono ?_
    rintro s ⟨pc, ⟨clean, leaving, frame, same, since, given⟩ | ⟨failed, done⟩⟩
    · exact ⟨pc, .inl ⟨_, mem, named, .inr clean, leaving, frame, same, since.less (by omega),
        given⟩⟩
    · exact ⟨pc, ended_refused site (.known _ mem named failed) (.inl rfl) (by omega) done⟩
  rw [ite_eq_left u19]
  -- the proof of work
  refine (accept_checked now site cover all verdict fresh (by omega) regs u20 u25 u26).bind ?_
  rintro ⟨_, v, heap2⟩ (⟨work, rfl, regs, v20, v26, now, fresh⟩ | ⟨bad, pc, done⟩)
  rotate_left
  · exact .done ⟨pc, ended_refused site (.work bad) (.inr (.inr new)) (by omega) done⟩
  -- the previous header
  refine (accept_parent now site cover all verdict fresh gap (by omega) regs v20 v26).bind ?_
  rintro ⟨_, w, heap3⟩ (⟨y, mem, named, clean, rfl, regs, w10, w19, w25, w26, now, fresh⟩ |
    ⟨none, pc, done⟩ | ⟨y, mem, named, failed, pc, done⟩)
  rotate_left
  · exact .done ⟨pc, ended_refused site (.missing none) (.inr (.inr new)) (by omega) done⟩
  · exact .done ⟨pc, ended_refused site (.previous y mem named failed) (.inr (.inr new))
      (by omega) done⟩
  -- the rules for the place in the chain
  refine (accept_context now site cover all verdict fresh (by omega) regs mem (by omega) w10 w19
    w25 w26).bind ?_
  rintro ⟨_, v, heap4⟩ (⟨rules, time, rfl, regs, v19, v20, v25, now, fresh⟩ | ⟨bad, pc, done⟩ |
    ⟨⟨t, clock, bad⟩, pc, done⟩)
  rotate_left
  · exact .done ⟨pc, ended_refused site (.context y mem named bad) (.inr (.inr new))
      (by omega) done⟩
  · exact .done ⟨pc, ended_refused site (.time t clock bad) (.inr (.inr new)) (by omega) done⟩
  -- the failed blocks
  refine (accept_ancestor now site cover all verdict fresh gap (by omega) mem regs v19 v20
    v25).bind ?_
  rintro ⟨_, w, heap5⟩ (⟨rfl, regs, now, fresh⟩ | ⟨n, failed, e, on, same, pc, done, index⟩)
  rotate_left
  · obtain ⟨leaving, frame, same', since, rejected⟩ := done
    exact .done ⟨pc, .inr (.inr ⟨_, .ancestor y mem named n failed e on same, .inr (.inr new),
      ⟨leaving, frame, same', since.less (by omega), rejected⟩, index⟩)⟩
  -- the new entry
  refine body_work now site cover fresh (by omega) regs fun enough => ?_
  refine (add_new now site cover all place fresh gap (by omega) more new mem named regs).mono ?_
  rintro s ⟨pc, leaving, frame, J, z, gone, added⟩
  exact ⟨pc, .inr (.inl ⟨leaving, frame, enough, y,
    ⟨new, mem, named, clean, work, rules, time⟩, J, z, gone,
    { added with since := added.since.less (by omega) }⟩)⟩

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
