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
  own : ∀ r ∈ own, GoOwned G.p G.H ⟨f, d, size + 48⟩ (fun x => G.I x ∨ J x) r.1 r.2 m
  /-- A new input was free at the entry, or it lies in a changed range. -/
  fresh : ∀ x, J x → ¬G.H.live first x ∨ ∃ r ∈ rs, Hits r x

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
    (mine : ∀ r ∈ own, GoOwned G.p G.H ⟨f, d, size + 48⟩ G.I r.1 r.2 m) :
    Phase G (fun _ => False) f d size args rs own first cost l m where
  stage := b.stage.later nofun nofun nofun
  words := b.words
  spent := b.spent.wider (fun r mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .head _
    · exact .tail _ (sub r mem)) le_rfl
  own := fun r mem => { mine r mem with
    apart := fun x one => one.elim ((mine r mem).apart x) nofun }
  fresh := nofun

/-- A stretch of the function ends the phase. The bytes `K` are new objects, and
the function may write the new ranges `mine`. -/
theorem close (P : Phase G J f d size args rs own first cost l m)
    (b : Body (G.later J m) f d size args qs m more l' out) (sub : ∀ r ∈ qs, r ∈ rs)
    (live : ∀ x, K x → G.H.live out x) (free : ∀ x, K x → ¬G.H.live m x)
    (new : ∀ r ∈ mine, GoOwned G.p G.H ⟨f, d, size + 48⟩ (fun x => G.I x ∨ J x ∨ K x) r.1 r.2 out) :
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
  own := fun r mem => (List.mem_append.mp mem).elim (new r) fun old => by
    have h := owned_joined (P.own r old) (b.spent.grown) free
    exact { h with apart := fun x one => h.apart x (or_assoc.mpr one) }
  fresh := fun x mem => mem.elim (P.fresh x) fun new =>
    .inl fun old => free x new (P.spent.grown.live x old)

/-- Stores to ranges that the function owns. They become inputs. A range is one
of those that the function may change, or it was free at the entry. -/
theorem write (P : Phase G J f d size args rs (mine ++ own) first cost l m)
    (writes : Changes mine m out)
    (place : ∀ r ∈ mine, r ∈ rs ∨ ∀ x, Hits r x → ¬G.H.live first x)
    (away : ∀ r ∈ mine, ∀ x, Hits r x → Outside (home G) x ∧ Outside own x)
    (inner : ∀ w ∈ l, w.1 + 8 ≤ size + 48) :
    Phase G (fun x => J x ∨ ∃ r ∈ mine, Hits r x) f d size args rs own first cost l out := by
  have mineOwn (r) (mem : r ∈ mine) := P.own r (List.mem_append_left _ mem)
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
    own := fun r mem => { (P.own r (List.mem_append_right _ mem)).after s.grown with
      apart := fun x one => (or_assoc.mpr one).elim
        ((P.own r (List.mem_append_right _ mem)).apart x) fun ⟨q, two, hit⟩ =>
          (away q two x hit).2 r mem }
    fresh := fun x mem => mem.elim (P.fresh x) fun ⟨r, one, hit⟩ =>
      (place r one).elim (fun old => .inr ⟨r, old, hit⟩) fun free => .inl (free x hit) }
  refine (writes x fun r one => ?_).trans (P.spent.kept x safe off)
  rcases place r one with old | free
  · exact off r (.tail _ old)
  · by_contra! inside
    exact free x inside safe.live

/-- The words that the function knows can be fewer. -/
theorem forget (P : Phase G J f d size args rs own first cost l m) (sub : ∀ w ∈ l', w ∈ l) :
    Phase G J f d size args rs own first cost l' m :=
  { P with words := fun w mem => P.words w (sub w mem) }

/-- A bound on the cost can grow. -/
theorem raise (P : Phase G J f d size args rs own first cost l m) (le : cost ≤ more) :
    Phase G J f d size args rs own first more l m :=
  { P with spent := P.spent.wider (fun _ h => h) le }

end Phase

end BtcLean.Impl.ISA.Handler
