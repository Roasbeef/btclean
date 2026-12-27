import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.NewHeader
import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Refusal
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Add
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Ancestor
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Checked
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Context
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Known
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Parent
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.RefuseWork
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Start

/-!
  # The body of `AcceptBlockHeader` of Core on x86-64

  Checked claims:
  * `accept_body`: the function comes to its epilogue with one of three results. The index has
    the header already, or the header is new and has passed all checks, or there is a reason for
    a rejection.
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain hiding Source Handed Host
open BtcLean.Impl.ISA.RV64.Chain.AcceptHeader (NewHeader Refusal markParts)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {fs a c log y : Word}
  {R : List (Word × Nat)} {d cost : Nat} {r u : Nat → Word} {m heap : Memory}
  {shows : Nat → Prop} {g : Flags}

/-- The memory that the function may change in every case: the stack, the state and the place for
the entry. -/
abbrev ownParts (r : Nat → Word) : List (Word × Nat) :=
  stackOf r :: (r 2, 72) :: if r 1 = 0#64 then [] else [(r 1, 8)]

/-- The number of requests of the function. -/
abbrev acceptCost (I : HeaderIndex) : Nat := indexCost I + I.nodes.length + 64

/-- The last argument says if the caller saw enough work. The function reads one byte of it. -/
abbrev enoughWork (r : Nat → Word) : Word := ((r 8).setWidth 8).setWidth 64

/-- The three results in front of the epilogue. -/
def Finished (p : Permissions) (H : Heap (UserData p)) (P : HeaderChainParams)
    (genesis : Hash256) (I : HeaderIndex) (x : BlockHeader) (fs c : Word) (shows : Nat → Prop)
    (r : Nat → Word) (m : Memory) (v : Nat → Word) (out : Memory) : Prop :=
  (∃ y ∈ I.nodes, I.name y = x.hash ∧
      (x.hash = genesis ∨ readLE m (y + 128#64) 4 &&& 96#64 = 0#64) ∧
      Accepted p H fs (ownParts r) (acceptCost I) r (y + 40#64) m v out) ∨
    (v 0 = 1#64 ∧ Rest r v ∧ Frame p fs r m out ∧ enoughWork r ≠ 0#64 ∧
      ∃ y, NewHeader P I x shows m y ∧ ∃ J z gone,
        Added p H c I J x y z gone (ownParts r ++ growParts I c) (acceptCost I) r m out) ∨
    ∃ code, Refusal P I x shows (enoughWork r) m code ∧
      (code = 3#64 ∨ code = 10#64 ∨ ¬I.Has x.hash) ∧
      Refused p H fs (ownParts r ++ markParts I c) (acceptCost I) r code m v out ∧
        ∃ t key, HeaderIndexAt (user p) H c (I.withChanged t key) out

/-- The changes are apart from the index. -/
theorem Site.ownGap (site : Site p (user p) lib H P genesis I x fs a c cost r m) :
    ∀ s ∈ ownParts r, ∀ q ∈ I.parts c, Apart s q := by
  intro s mem q part
  obtain ⟨one, two, three⟩ := site.indexGap q part
  simp only [ownParts, List.mem_cons] at mem
  rcases mem with rfl | rfl | mem
  · exact one.mono (.head (by decide))
  · exact two
  · split at mem
    · exact absurd mem List.not_mem_nil
    · rename_i some
      rw [List.mem_singleton.mp mem]
      exact three some

/-- A rejection that did not change the index. -/
private theorem finished_refused {code : Word} {v : Nat → Word} {out : Memory}
    (site : Site p (user p) lib H P genesis I x fs a c (acceptCost I) r m)
    (reason : Refusal P I x shows (enoughWork r) m code)
    (new : code = 3#64 ∨ code = 10#64 ∨ ¬I.Has x.hash) (few : d ≤ acceptCost I)
    (done : Refused p H fs (ownParts r) d r code m v out) :
    Finished p H P genesis I x fs c shows r m v out := by
  obtain ⟨no, rest, frame, same, since, rejected⟩ := done
  exact .inr (.inr ⟨code, reason, new, ⟨no, rest, frame, same, (since.parts fun q mem =>
    ⟨q, List.mem_append_left _ mem, .refl⟩).less few, rejected⟩, I.changed, I.changedKey,
      site.index.since since same (fun zero => site.host.null zero.2) site.ownGap⟩)

/-- The function rejects the header if the caller did not see enough work. -/
private theorem body_work (now : Inside p H fs x (ownParts r) d [] r m heap)
    (site : Site p (user p) lib H P genesis I x fs a c (acceptCost I) r m)
    (cover : Cover p lib H shows log c) (fresh : FreshState (user p) H (r 2) heap)
    (few : d + 20 ≤ acceptCost I) (ready : Ready c r u heap)
    (next : enoughWork r ≠ 0#64 → ∀ g,
      Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 400#64, u, g, heap, fs⟩
        (Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs
          (Finished p H P genesis I x fs c shows r m))) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 240#64, u, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs
        (Finished p H P genesis I x fs c shows r m)) := by
  have ⟨u4, u5, u3, u12, u13, u14, df, s2, s8⟩ := ready
  have stack := site.stack
  have ⟨guard, guardFixed, keep, bytes, null⟩ := site.host
  have code' := now.frame.code.index .acceptBlockHeader
  x_run code' 253 400
  refine leads_branch (fun yes => ?_) fun no => ?_
  · exact (refuse_work now site cover (.head _) (.tail _ (.head _)) fresh few ready).mono
      fun s ⟨pc, base, done⟩ => ⟨pc, base, finished_refused site
        (.total (congrArg (BitVec.setWidth 64) yes)) (.inr (.inl rfl)) (by omega) done⟩
  · exact next (fun none => no (by bv_omega)) _

set_option maxRecDepth 65536 in
/-- The function comes to its epilogue with one of the three results. -/
theorem accept_body (site : Site p (user p) lib H P genesis I x fs a c (acceptCost I) r m)
    (cover : Cover p lib H shows log c) (more : I.nodes.length + 1 < 2 ^ 22) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase, r, g, m, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs
        (Finished p H P genesis I x fs c shows r m)) := by
  have all : stackOf r ∈ ownParts r := .head _
  have verdict : (r 2, 72) ∈ ownParts r := .tail _ (.head _)
  have place (some : r 1 ≠ 0#64) : (r 1, 8) ∈ ownParts r := by simp [ownParts, some]
  have gap := site.ownGap
  have size : acceptCost I = indexCost I + I.nodes.length + 64 := rfl
  have low : Part (stackOf r) (wholeOf r) := .head (by decide)
  refine (accept_start site cover).bind ?_
  rintro ⟨pc, u, g, heap, _⟩ ⟨rfl, now, regs, u6, found, which⟩
  dsimp only at now regs u6 found which
  have fresh : FreshState (user p) H (r 2) heap := now.fresh site site.state
    (now.texts.step.copy site.state.taken (List.forall_mem_singleton.mpr
      (site.stateGap.mono low)))
  have node (y : Word) (mem : y ∈ I.nodes) : Copy m heap y y 200 := now.texts.step.copy
    (site.index.table.live y mem) (List.forall_mem_singleton.mpr
      ((site.indexGap (y, 200) (I.table_part (by simp [tableParts, mem]))).1.mono low))
  have now := now.widen (S := ownParts r) (List.forall_mem_singleton.mpr ⟨_, all, .refl⟩)
  rcases which with ⟨rfl, first⟩ | ⟨rfl, other⟩
  · refine body_work now site cover fresh (by omega) regs.ready fun enough g => ?_
    refine (add_known now site cover all place fresh gap (by omega) more (first ▸ site.known)
      (by omega) regs.ready).mono ?_
    rintro s ⟨pc, base, y, mem, named, yes, rest, frame, same, since, given⟩
    exact ⟨pc, base, .inl ⟨y, mem, named, .inl first, yes, rest, frame, same,
      since.less (by omega), given⟩⟩
  -- the search for the header
  have ⟨u4, u5, u3, u12, u13, u14, u15, df, s2, s8⟩ := regs
  have stack := site.stack
  have ⟨guard, guardFixed, keep, bytes, null⟩ := site.host
  have code' := now.frame.code.index .acceptBlockHeader
  x_run code' 167 928
  refine leads_branch (fun none => ?_) fun some => ?_
  rotate_left
  · obtain ⟨zero, _⟩ | ⟨mem, named⟩ := found
    · exact absurd zero some
    refine (accept_known now site cover all verdict place fresh (by omega) regs mem rfl
      (node _ mem)).mono ?_
    rintro s ⟨pc, base, ⟨clean, yes, rest, frame, same, since, given⟩ | ⟨failed, done⟩⟩
    · exact ⟨pc, base, .inl ⟨_, mem, named, .inr clean, yes, rest, frame, same,
        since.less (by omega), given⟩⟩
    · exact ⟨pc, base, finished_refused site (.known _ mem named failed) (.inl rfl)
          (by omega) done⟩
  have new : ¬I.Has x.hash := by
    rw [none] at found
    rcases found with ⟨_, new⟩ | ⟨mem, _⟩
    · exact new
    · exact absurd ((site.index.table.nodes _ mem).shown.read.2 0 (by decide)).2 null
  -- the proof of work
  refine (accept_checked now site cover all verdict fresh (by omega) regs u6).bind ?_
  rintro ⟨_, v, g, heap2, _⟩ (⟨work, rfl, rfl, regs, now, fresh⟩ | ⟨bad, pc, base, done⟩)
  rotate_left
  · exact .done ⟨pc, base, finished_refused site (.work bad) (.inr (.inr new))
      (by omega) done⟩
  dsimp only at regs now fresh
  -- the previous header
  refine (accept_parent now site cover all verdict fresh gap (by omega) regs).bind ?_
  rintro ⟨_, w, g, heap3, _⟩ (⟨y, mem, named, clean, rfl, rfl, linking⟩ |
    ⟨none, pc, base, done⟩ | ⟨y, mem, named, failed, pc, base, done⟩)
  rotate_left
  · exact .done ⟨pc, base, finished_refused site (.missing none) (.inr (.inr new))
      (by omega) done⟩
  · exact .done ⟨pc, base, finished_refused site (.previous y mem named failed)
      (.inr (.inr new)) (by omega) done⟩
  dsimp only at linking
  -- the rules for the place in the chain
  refine (accept_context site cover all verdict gap (by omega) mem (by omega) linking).bind ?_
  rintro ⟨_, v, g, heap4, _⟩ (⟨rules, time, rfl, rfl, extending⟩ | ⟨bad, pc, base, done⟩ |
    ⟨⟨t, clock, bad⟩, pc, base, done⟩)
  rotate_left
  · exact .done ⟨pc, base, finished_refused site (.context y mem named bad)
      (.inr (.inr new)) (by omega) done⟩
  · exact .done ⟨pc, base, finished_refused site (.time t clock bad) (.inr (.inr new))
      (by omega) done⟩
  dsimp only at extending
  -- the failed blocks
  refine (accept_ancestor site cover all verdict gap (by omega) mem clean extending).bind ?_
  rintro ⟨_, w, g, heap5, _⟩ (⟨rfl, rfl, ⟨ready, _⟩, now, fresh⟩ |
    ⟨n, failed, e, on, same, pc, base, ⟨no, rest, frame, same', since, rejected⟩, index⟩)
  rotate_left
  · exact .done ⟨pc, base, .inr (.inr ⟨_, .ancestor y mem named n failed e on same, .inr (.inr new),
      ⟨no, rest, frame, same', since.less (by omega), rejected⟩, index⟩)⟩
  dsimp only at ready now fresh
  -- the new entry
  refine body_work now site cover fresh (by omega) ready fun enough g => ?_
  refine (add_new now site cover all place fresh gap (by omega) more new mem named ready).mono ?_
  rintro s ⟨pc, base, yes, rest, frame, J, z, gone, added⟩
  exact ⟨pc, base, .inr (.inl ⟨yes, rest, frame, enough, y,
    ⟨new, mem, named, clean, work, rules, time⟩, J, z, gone,
    { added with since := added.since.less (by omega) }⟩)⟩

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
