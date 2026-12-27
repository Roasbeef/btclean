import BtcLean.Impl.ISA.HandlerBody
import BtcLean.Impl.ISA.LoopKept

/-!
  # A function that makes new inputs for its own callees

  `Handler.Body` fixes the inputs of a function for its whole run. A function such
  as verifyWitnessProgram creates a script and passes it on. So its run has
  phases. A phase starts with the present memory as the reference, and the new
  objects are inputs of the later phases.

  Checked claims:
  * `Stage.later`: new objects can become inputs.
  * `Phase.close`: a stretch of the function ends a phase and starts the next one.
  * `Phase.write`: so do stores to ranges that the function owns.
  * `Phase.local_`: stores to the frame keep the phase.
-/

namespace BtcLean.Impl.ISA.Handler

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Segwit (look)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- More inputs, and a later memory with their values. -/
def Ground.later (G : Ground) (J : Word → Prop) (m : Memory) : Ground :=
  { G with
    I := fun x => G.I x ∨ J x
    start := m }

/-- The start of a phase. The inputs are those of the function and `J`. The
function has changed its argument slots and the ranges `rs` since the memory
`first`. It still owns the ranges `own`. -/
structure Phase (G : Ground) (J : Word → Prop) (f : Word) (d size args : Nat)
    (rs own : List (Word × Nat)) (first : Memory) (cost : Nat) (l : List (Nat × Word))
    (m : Memory) : Prop where
  /-- The stack area, the inputs and the main stack. -/
  stage : Stage (G.later J m) ⟨f, d, size + 48⟩ m
  /-- The known words of the frame. -/
  words : FrameWords m f l
  /-- The change since the entry. -/
  spent : GoSpent G.H (f + word size) ((f + word (size + 8), args) :: rs) cost first m
  /-- The ranges that the function may still write. -/
  owned : ∀ r ∈ own, GoOwned G.p G.H ⟨f, d, size + 48⟩ (fun x => G.I x ∨ J x) r.1 r.2 m
  /-- Such a range has its first value, or it was free at the entry. -/
  old : ∀ r ∈ own, (r ∈ rs ∧ ∀ x, Hits r x → m x = G.start x) ∨ ∀ x, Hits r x → ¬G.H.live first x
  /-- These ranges do not meet each other or the main stack. -/
  apart : own.Pairwise Apart ∧ ∀ r ∈ own, ∀ x, Hits r x → Outside (home G) x
  /-- A new input was free at the entry, or it lies in a changed range. -/
  fresh : ∀ x, J x → ¬G.H.live first x ∨ ∃ r ∈ rs, Hits r x
  /-- The first inputs have their values. -/
  same : ∀ x, G.I x → m x = G.start x

variable {G : Ground} {a : StackArea} {f : Word} {m first out : Memory} {J K : Word → Prop}
  {d D size args cost more : Nat} {rs qs own mine : List (Word × Nat)} {l l' : List (Nat × Word)}
  {r : Word × Nat} {items : List Item}

/-- The same ground in one step. -/
theorem Ground.later_later : (G.later J m).later K out = G.later (fun x => J x ∨ K x) out := by
  unfold Ground.later
  congr 1
  funext x
  exact propext or_assoc

/-- New objects can become inputs. -/
theorem Stage.later (h : Stage G a m) (off : ∀ x, J x → a.Off x)
    (safe : ∀ x, J x → G.H.Safe a.sp m x) (apart : ∀ x, J x → Outside (home G) x) :
    Stage (G.later J m) a m where
  frame := h.frame.rebase.protect off safe
  lined := h.lined
  wide := h.wide
  read := h.read
  fixed := ⟨h.fixed.1.mono fun _ => .inl, h.fixed.2.mono fun _ => .inl⟩
  header := by
    have one := h.frame.read h.fixed.1
    have two := h.frame.read (h.fixed.2.field 0 8 (by decide))
    have three := h.frame.read (h.fixed.2.field 8 1 (by decide))
    rw [show G.vm + 304 + BitVec.ofNat 64 0 = G.vm + 304 from BitVec.add_zero _] at two
    rw [show G.vm + 304 + BitVec.ofNat 64 8 = G.vm + 312 from BitVec.add_assoc _ _ _] at three
    exact ⟨one.trans h.header.1, two.trans h.header.2.1, three.trans h.header.2.2⟩
  depth := { h.depth with
    apart := fun x mem => mem.elim (h.depth.apart x) fun new => apart x new _ (.head _) }
  rows := { h.rows with
    apart := fun x mem => mem.elim (h.rows.apart x) fun new => apart x new _ (.tail _ (.head _)) }
  apart := h.apart

namespace Phase

/-- A phase as the start of a body. -/
theorem body (P : Phase G J f d size args rs own first cost l m) (only : ∀ r ∈ qs, r ∈ home G) :
    Body (G.later J m) f d size args qs m 0 l m :=
  ⟨P.stage, P.words, .refl, only⟩

/-- The first phase after the prologue. -/
theorem start (b : Body G f d size args qs first cost l m) (sub : ∀ r ∈ qs, r ∈ rs)
    (mine : ∀ r ∈ own, GoOwned G.p G.H ⟨f, d, size + 48⟩ G.I r.1 r.2 m)
    (old : ∀ r ∈ own, r ∈ rs ∧ ∀ x, Hits r x → m x = G.start x)
    (apart : own.Pairwise Apart ∧ ∀ r ∈ own, ∀ x, Hits r x → Outside (home G) x) :
    Phase G (fun _ => False) f d size args rs own first cost l m where
  stage := b.stage.later nofun nofun nofun
  words := b.words
  spent := b.spent.wider (fun r mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .head _
    · exact .tail _ (sub r mem)) le_rfl
  owned := fun r mem => { mine r mem with
    apart := fun x one => one.elim ((mine r mem).apart x) nofun }
  old := fun r mem => .inl (old r mem)
  apart := apart
  fresh := nofun
  same := b.stage.frame.same

/-- A stretch of the function ends the phase. The bytes `K` are new objects, and
the function may write the new ranges `mine`. -/
theorem close (P : Phase G J f d size args rs own first cost l m)
    (b : Body (G.later J m) f d size args qs m more l' out) (few : args ≤ 40)
    (sub : ∀ r ∈ qs, r ∈ rs)
    (live : ∀ x, K x → G.H.live out x) (free : ∀ x, K x → ¬G.H.live m x)
    (new : ∀ r ∈ mine, GoOwned G.p G.H ⟨f, d, size + 48⟩ (fun x => G.I x ∨ J x ∨ K x) r.1 r.2 out ∧
      ∀ x, Hits r x → ¬G.H.live m x)
    (pair : mine.Pairwise Apart) (away : ∀ r ∈ own, ∀ x, Hits r x → Outside qs x) :
    Phase G (fun x => J x ∨ K x) f d size args rs (mine ++ own) first (cost + more) l' out where
  stage := by
    rw [← Ground.later_later (m := m)]
    refine b.stage.later (fun x new => P.stage.frame.used.free_off P.stage.frame.held (free x new))
      (fun x new => GoHeap.fresh_safe P.stage.frame.used.whole (free x new) (live x new))
      fun x new r mem => ?_
    simp only [home, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact P.stage.depth.clear (free x new)
    · exact P.stage.rows.clear (free x new)
  words := b.words
  spent := P.spent.trans (b.spent.wider (fun r mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .head _
    · exact .tail _ (sub r mem)) le_rfl)
  owned := fun r mem => (List.mem_append.mp mem).elim (fun mem => (new r mem).1) fun old => by
    have h := owned_joined (P.owned r old) (b.spent.grown) free
    exact { h with apart := fun x one => h.apart x (or_assoc.mpr one) }
  old := fun r mem => (List.mem_append.mp mem).elim
    (fun one => .inr fun x hit old => (new r one).2 x hit (P.spent.grown.live x old))
    fun one => (P.old r one).imp_left fun ⟨two, same⟩ => ⟨two, fun x hit => by
      refine (b.spent.kept x ?_ fun q mem => ?_).trans (same x hit)
      · have fr := P.stage.frame
        have ⟨s, o⟩ : G.H.Safe f m x ∧ (⟨f, d, size + 48⟩ : StackArea).Off x := by
          obtain ⟨i, lt, rfl⟩ := hit.offset
          exact ⟨(P.owned r one).safe.2 i lt, (P.owned r one).off.2 i lt⟩
        have high := (fr.held.base fr.held.write).1
        dsimp only at high
        refine ⟨s.live, s.user, ?_⟩
        have base : (f + word size).toNat = f.toNat + size := by
          rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
          omega
        have far := fr.held.off_high (off := 0) (n := size + 48) o (by dsimp only; omega)
        have place : x.toNat < (G.later J m).H.floor ∨ f.toNat ≤ x.toNat := s.high
        dsimp only at far
        rw [show f + word 0 = f from BitVec.add_zero _, BitVec.toNat_sub] at far
        rw [base]
        omega
      · rcases List.mem_cons.mp mem with rfl | mem
        · obtain ⟨i, lt, rfl⟩ := hit.offset
          exact P.stage.frame.held.off_high ((P.owned r one).off.2 i lt) (by dsimp only; omega)
        · exact away r one x hit q mem⟩
  apart := by
    refine ⟨List.pairwise_append.mpr ⟨pair, P.apart.1, fun r one q two x hit other => ?_⟩,
      fun r mem x hit => (List.mem_append.mp mem).elim (fun one => ?_) fun one =>
        P.apart.2 r one x hit⟩
    · obtain ⟨i, lt, rfl⟩ := other.offset
      exact (new r one).2 _ hit ((P.owned q two).safe.2 i lt).live
    · intro q two
      simp only [home, List.mem_cons, List.not_mem_nil, or_false] at two
      rcases two with rfl | rfl
      · exact P.stage.depth.clear ((new r one).2 x hit)
      · exact P.stage.rows.clear ((new r one).2 x hit)
  fresh := fun x mem => mem.elim (P.fresh x) fun new =>
    .inl fun old => free x new (P.spent.grown.live x old)
  same := fun x mem => (b.stage.frame.same x (.inl mem)).trans (P.same x mem)

/-- The inputs of the old phase have the same values in the new one. -/
theorem kept (b : Body (G.later J m) f d size args qs m more l' out) :
    ∀ x, G.I x ∨ J x → (G.I x ∨ J x ∨ K x) ∧ out x = m x := fun x mem =>
  ⟨or_assoc.mp (.inl mem), b.stage.frame.same x mem⟩

/-- Stores to ranges that the function owns. They become inputs. A range is one
of those that the function may change, or it was free at the entry. -/
theorem write (P : Phase G J f d size args rs (mine ++ own) first cost l m)
    (writes : Changes mine m out) (inner : ∀ w ∈ l, w.1 + 8 ≤ size + 48) :
    Phase G (fun x => J x ∨ ∃ r ∈ mine, Hits r x) f d size args rs own first cost l out := by
  have place (r) (mem : r ∈ mine) : r ∈ rs ∨ ∀ x, Hits r x → ¬G.H.live first x :=
    (P.old r (List.mem_append_left _ mem)).imp_left And.left
  have pairs := List.pairwise_append.mp P.apart.1
  have away (r) (mem : r ∈ mine) (x) (hit : Hits r x) : Outside (home G) x ∧ Outside own x :=
    ⟨P.apart.2 r (List.mem_append_left _ mem) x hit, fun q two =>
      Nat.le_of_not_lt fun other => pairs.2.2 r mem q two x hit other⟩
  have mineOwn (r) (mem : r ∈ mine) := P.owned r (List.mem_append_left _ mem)
  have safe {x : Word} {r : Word × Nat} (mem : r ∈ mine) (hit : Hits r x) :
      (⟨f, d, size + 48⟩ : StackArea).Off x ∧ G.H.Safe f m x := by
    obtain ⟨i, lt, rfl⟩ := hit.offset
    exact ⟨(mineOwn r mem).off.2 i lt, (mineOwn r mem).safe.2 i lt⟩
  have s : GoSpent G.H f mine 0 m out := .plain (fun x records => writes x fun r mem => by
    by_contra! inside
    exact (safe mem inside).2.user records) fun x _ off => writes x off
  have apart : ∀ x, (G.later J m).I x → Outside mine x := fun x mem r one =>
    (mineOwn r one).apart x mem
  have now : Stage (G.later J m) ⟨f, d, size + 48⟩ out := { P.stage with
    frame := s.frame P.stage.frame apart
    depth := P.stage.depth.after s.grown
    rows := P.stage.rows.after s.grown }
  refine {
    stage := by
      rw [← Ground.later_later (m := m)]
      exact now.later (fun x ⟨r, mem, hit⟩ => (safe mem hit).1)
        (fun x ⟨r, mem, hit⟩ => (safe mem hit).2.grown s.grown)
        fun x ⟨r, mem, hit⟩ => (away r mem x hit).1
    words := P.words.spent s (fun r mem => P.stage.frame.slot (inner r mem)) fun w mem r one =>
      ((mineOwn r one).frame P.stage.frame (inner w mem)).flip
    spent := ⟨P.spent.grown.trans s.grown, fun x safe off => ?_⟩
    owned := fun r mem => { (P.owned r (List.mem_append_right _ mem)).after s.grown with
      apart := fun x one => (or_assoc.mpr one).elim
        ((P.owned r (List.mem_append_right _ mem)).apart x) fun ⟨q, two, hit⟩ =>
          (away q two x hit).2 r mem }
    old := fun r mem => (P.old r (List.mem_append_right _ mem)).imp_left fun ⟨one, same⟩ =>
      ⟨one, fun x hit => (writes x fun q two => Nat.le_of_not_lt fun other =>
        pairs.2.2 q two r mem x other hit).trans (same x hit)⟩
    apart := ⟨pairs.2.1, fun r mem => P.apart.2 r (List.mem_append_right _ mem)⟩
    fresh := fun x mem => mem.elim (P.fresh x) fun ⟨r, one, hit⟩ =>
      (place r one).elim (fun old => .inr ⟨r, old, hit⟩) fun free => .inl (free x hit)
    same := fun x mem => (writes x (apart x (.inl mem))).trans (P.same x mem) }
  refine (writes x fun r one => ?_).trans (P.spent.kept x safe off)
  rcases place r one with old | free
  · exact off r (.tail _ old)
  · by_contra! inside
    exact free x inside safe.live

/-- The inputs keep their values. -/
theorem write_kept (P : Phase G J f d size args rs (mine ++ own) first cost l m)
    (writes : Changes mine m out) : ∀ x, G.I x ∨ J x →
      (G.I x ∨ J x ∨ ∃ r ∈ mine, Hits r x) ∧ out x = m x := fun x mem =>
  ⟨or_assoc.mp (.inl mem), writes x fun r one =>
    (P.owned r (List.mem_append_left _ one)).apart x mem⟩

/-- Stores to the frame. -/
theorem local_ (P : Phase G J f d size args rs own first cost l m)
    (writes : Changes [(f + word 0, size)] m out) (words : FrameWords out f l') :
    Phase G J f d size args rs own first cost l' out := by
  have fr := P.stage.frame
  have s : GoSpent G.H f [(f + word 0, size)] 0 m out :=
    .slots fr writes (by dsimp only; omega) (.head _)
  exact {
    stage := by
      have b := P.stage.next (s.wider (qs := spots G.vm G.main G.rows (f + word 0) size)
        (by simp [spots]) le_rfl) (by dsimp only; omega)
      rw [show G.later J out = (G.later J m).later (fun _ => False) out from ?_]
      · exact b.later nofun nofun nofun
      · unfold Ground.later
        simp only [or_false]
    words := words
    spent := by
      have up := rise (k := 0) (qs := (f + word (size + 8), args) :: rs) fr (Nat.zero_le _)
        (by rw [show f - word 0 = f from BitVec.sub_zero _]; exact s) fun r one =>
          .inl ⟨0, size, List.mem_singleton.mp one, by omega⟩
      exact P.spent.trans up
    owned := fun r mem => (P.owned r mem).after s.grown
    old := fun r mem => (P.old r mem).imp_left fun ⟨one, same⟩ => ⟨one, fun x hit =>
      (writes x fun q two => by
        obtain rfl := List.mem_singleton.mp two
        obtain ⟨i, lt, rfl⟩ := hit.offset
        exact fr.held.off_high ((P.owned r mem).off.2 i lt) (by dsimp only; omega)).trans
          (same x hit)⟩
    apart := P.apart
    fresh := P.fresh
    same := fun x mem => (writes x fun r one => by
      obtain rfl := List.mem_singleton.mp one
      exact fr.spare (l := 0) (by dsimp only; omega) x (.inl mem)).trans (P.same x mem) }

/-- The inputs keep their values. -/
theorem local_kept (P : Phase G J f d size args rs own first cost l m)
    (writes : Changes [(f + word 0, size)] m out) :
    ∀ x, G.I x ∨ J x → (G.I x ∨ J x) ∧ out x = m x := fun x mem =>
  ⟨mem, writes x fun r one => by
    obtain rfl := List.mem_singleton.mp one
    exact P.stage.frame.spare (l := 0) (by dsimp only; omega) x mem⟩

/-- The words that the function knows can be fewer. -/
theorem forget (P : Phase G J f d size args rs own first cost l m) (sub : ∀ w ∈ l', w ∈ l) :
    Phase G J f d size args rs own first cost l' m :=
  { P with words := fun w mem => P.words w (sub w mem) }

/-- The function may change more ranges. -/
theorem wider (P : Phase G J f d size args rs own first cost l m) (sub : ∀ r ∈ rs, r ∈ qs) :
    Phase G J f d size args qs own first cost l m :=
  { P with
    spent := P.spent.wider (fun r mem => (List.mem_cons.mp mem).elim (fun one => one ▸ .head _)
      fun one => .tail _ (sub r one)) le_rfl
    old := fun r mem => (P.old r mem).imp_left fun one => ⟨sub r one.1, one.2⟩
    fresh := fun x mem => (P.fresh x mem).imp_right fun ⟨r, one, hit⟩ => ⟨r, sub r one, hit⟩ }

/-- The room that is left. -/
theorem room (P : Phase G J f d size args rs own first cost l m)
    (rich : cost + more ≤ G.H.room first) : more ≤ G.H.room m := by
  have := P.spent.grown.room
  omega

/-- A bound on the cost can grow. -/
theorem raise (P : Phase G J f d size args rs own first cost l m) (le : cost ≤ more) :
    Phase G J f d size args rs own first more l m :=
  { P with spent := P.spent.wider (fun _ h => h) le }

end Phase

end BtcLean.Impl.ISA.Handler
