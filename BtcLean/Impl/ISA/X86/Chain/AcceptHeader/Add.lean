import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Added
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.IndexCall
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Tail

/-!
  # The acceptance of a header in `AcceptBlockHeader` of Core on x86-64

  Checked claims:
  * `add_known`: the function accepts a header that the index already has.
  * `add_new`: the function makes an entry for a new header, and the index stays correct.
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Consensus.Pow (coreChainWork)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain hiding Source Handed Host IndexCover IndexSite
  insertParts wroteParts handed_back Reached reached leads_pause
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {fs a c y log : Word}
  {R : List (Word × Nat)} {d cost : Nat} {r u : Nat → Word} {m heap : Memory}
  {shows : Nat → Prop} {g : Flags}

/-- The index has the header. The function gives the entry to the caller. -/
theorem add_known (now : Inside p H fs x R d [] r m heap)
    (site : Site p (user p) lib H P genesis I x fs a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (place : r 1 ≠ 0#64 → (r 1, 8) ∈ R)
    (fresh : FreshState (user p) H (r 2) heap)
    (gap : ∀ s ∈ R, ∀ q ∈ I.parts c, Apart s q) (few : d + 24 ≤ cost)
    (more : I.nodes.length + 1 < 2 ^ 22) (known : I.Has x.hash) (enough : d + indexCost I ≤ cost)
    (ready : Ready c r u heap) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 400#64, u, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs fun v out =>
        ∃ y ∈ I.nodes, I.name y = x.hash ∧
          Accepted p H fs R (d + 24) r (y + 40#64) m v out) := by
  have stack := site.stack
  refine from_there (index_call (rest := []) site cover.index all gap enough more trivial
    (by decide) (fun new => absurd known new) ready now fresh) ?_
  rintro v g out ⟨old, now, fresh, same, ⟨y, mem, named, at_, stores⟩ | ⟨new, _⟩, ready⟩
  · have step : Since H [] [(r 4 - 4808#64, 4568)] 0 old out := .changes stores (by
      simpa using taken_part (now.texts.step.owned site.stackTaken) (by region))
    have now := now.quiet site all (step.parts (by simpa using by region)) same
    have shown : Shown (reads p) 8 (y, 200) := (site.index.table.nodes y mem).shown
    exact (accept_tail now site cover all place few (ready (changes_copy stores (by
      simpa using by region))) at_ (by region)).mono
      fun s ⟨pc, base, done⟩ => ⟨pc, base, y, mem, named, done⟩
  · exact absurd known new

/-- The places of the result for the caller. -/
abbrev lastParts (r : Nat → Word) : List (Word × Nat) :=
  stackOf r :: if r 1 = 0#64 then [] else [(r 1, 8)]

/-- The index does not have the header. The function makes an entry on top of the entry in the
node `y` and gives it to the caller. -/
theorem add_new (now : Inside p H fs x R d [] r m heap)
    (site : Site p (user p) lib H P genesis I x fs a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (place : r 1 ≠ 0#64 → (r 1, 8) ∈ R)
    (fresh : FreshState (user p) H (r 2) heap)
    (gap : ∀ s ∈ R, ∀ q ∈ I.parts c, Apart s q) (few : d + indexCost I + 24 ≤ cost)
    (more : I.nodes.length + 1 < 2 ^ 22) (new : ¬I.Has x.hash) (mem : y ∈ I.nodes)
    (previous : I.name y = x.prevBlockHash) (ready : Ready c r u heap) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 400#64, u, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs fun v out =>
        v 0 = 1#64 ∧ Rest r v ∧ Frame p fs r m out ∧ ∃ J z gone,
          Added p H c I J x y z gone (R ++ growParts I c) (d + indexCost I + 24) r m out) := by
  refine from_there (call_new (S := lastParts r) (site.less few) cover.index all gap mem previous
    new more ready now fresh) ?_
  rintro v g mid ⟨z, J, gone, v0, ready, growth, site', now, link⟩
  obtain ⟨⟨b, n, ks, t, key, perm, rfl⟩, old, unused, whole, same, own, live, status⟩ := growth
  refine (accept_tail now site' cover (.head _) (fun some => by simp [lastParts, some])
    (by omega) ready v0 (by region)).mono ?_
  rintro ⟨_, w, _, out, _⟩ ⟨pc, base, yes, rest, frame, later, since, given⟩
  dsimp only at pc base yes rest frame later since given
  -- the last calls keep the new entry
  have away : ∀ s ∈ lastParts r, ∀ q ∈ (I.grown z x (I.branch y) (nextBest m I.best (z + 40#64)
      (coreChainWork (x :: (I.branch y).headers))) b n ks t key).parts c, Apart s q := by
    intro s mem q part
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (site'.indexGap q part).1.mono (by region)
    · split at mem
      · exact absurd mem List.not_mem_nil
      · rename_i some
        rw [List.mem_singleton.mp mem]
        exact (site'.indexGap q part).2.2 some
  have node : Copy mid out z z 200 := since.copy (H.block_owned live) fun s mem =>
    away s mem (z, 200) (HeaderIndex.table_part (by
      simp [tableParts, HeaderIndex.grown, perm.mem_iff]))
  have parts : ∀ s ∈ lastParts r, ∃ q ∈ R ++ growParts I c, Part s q := by
    intro s mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, List.mem_append_left _ all, .refl⟩
    · split at mem
      · exact absurd mem List.not_mem_nil
      · rename_i some
        rw [List.mem_singleton.mp mem]
        exact ⟨_, List.mem_append_left _ (place some), .refl⟩
  refine ⟨pc, base, yes, rest, { frame with link := frame.link.trans link },
    I.grown z x (I.branch y) _ b n ks t key, z, gone,
    same.trans later, whole.after since fun q mem => .inl (parts q mem), given, old, unused, perm,
    rfl, rfl, ⟨rfl, rfl⟩, rfl, by x_fact, ?_⟩
  refine site'.index.since since (frozen_sealed later fun s mem => ?_)
    (fun zero => site.host.null zero.2) away
  have part : Part s (z, 200) := by
    simp only [entrySeal, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> region
  intro i lt
  obtain ⟨j, small, eq⟩ := (part _ (hits_offset lt)).offset
  exact (congrArg out eq).symm.trans ((node j small).trans (congrArg mid eq))

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
