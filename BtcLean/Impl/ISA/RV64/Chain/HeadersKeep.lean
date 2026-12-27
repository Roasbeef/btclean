import BtcLean.Impl.ISA.RV64.Chain.AcceptFrame
import BtcLean.Impl.ISA.RV64.Chain.Go.Resume
import BtcLean.Impl.ISA.RV64.Chain.HeadersMore

/-!
  # The block index and the header chain as inputs

  The first part of maybeAcceptBlockHeader only reads the block index and the
  view of the header chain. So they are inputs of this part, except for two
  counters in the locks.

  Checked claims:
  * `HeadersAt.lasting`, `HeadersAt.ready`: these ranges can become inputs, and
    the first part writes to none of them.
  * `HeadersAt.index`, `HeadersAt.viewAt`: the index and the view as inputs.
  * `HeadersAt.stay`: the state is the same behind a part that ends with free
    locks.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus
open Wide Go

variable {G : Program} {V : IndexView} {P : HeaderChainParams} {S : Given} {m heap : Memory}
  {i v p : Word} {s : HeaderStore} {T : Hash256 → List BlockHeader} {H : Hash256}
  {u : Nat → Word} {cap depth cost : Nat}

/-- The ranges of the index and of the view that the first part only reads. -/
def HeaderStore.kept (s : HeaderStore) (i v : Word) : List (Word × Nat) :=
  [(i + 24#64, 16), (i + 44#64, 4), (i + 56#64, 8), (v + 8#64, 24), (s.array, 8 * s.room)] ++
    (s.map ++ s.marks)

/-- These ranges can become inputs. -/
theorem HeadersAt.lasting (h : HeadersAt G V P S m i v s T H)
    (ready : Ready G S u m [(u 2 + 8#64, 24), (u 10 + 240#64, 16), (i + 24#64, 24),
      (i + 56#64, 8), (v, 32), (s.array, 8 * s.room)] (s.map ++ s.marks) depth cost)
    (off : Off G (i, 64)) (off' : Off G (v, 32)) : ∀ r ∈ s.kept i v, Lasting G m r := by
  have low := ready.held
  refine List.forall_mem_append.mpr ⟨?_, fun r mem =>
    (h.off r (.tail _ mem)).lasting (ready.shown r mem)⟩
  have lock : Lasting G m (i + 24#64, 24) := (off.part (by region)).lasting (low _ (by simp))
  have view : Lasting G m (v, 32) := off'.lasting (low _ (by simp))
  have dirty : Lasting G m (i + 56#64, 8) := (off.part (by region)).lasting (low _ (by simp))
  have array : Lasting G m (s.array, 8 * s.room) :=
    (h.off _ (.head _)).lasting (low _ (by simp))
  exact List.forall_mem_cons.mpr ⟨lock.part (by region), List.forall_mem_cons.mpr
    ⟨lock.part (by region), List.forall_mem_cons.mpr ⟨dirty, List.forall_mem_cons.mpr
      ⟨view.part (by region), List.forall_mem_cons.mpr ⟨array, fun _ mem => (nomatch mem)⟩⟩⟩⟩⟩

/-- The first part writes to none of them. -/
theorem HeadersAt.ready (h : HeadersAt G V P S m i v s T H)
    (ready : Ready G S u m [(u 2 + 8#64, 24), (u 10 + 240#64, 16), (i + 24#64, 24),
      (i + 56#64, 8), (v, 32), (s.array, 8 * s.room)] (s.map ++ s.marks) depth cost)
    (off : Off G (i, 64)) (off' : Off G (v, 32)) :
    Ready G (S.keep m (s.kept i v)) u m (acceptWrites u i v) [] depth cost := by
  have apart := (ready.known (l := [])).separate
  simp only [Separate, List.append_nil, and_true] at apart
  obtain ⟨b₀, b₁, b₂, b₃, b₄, -⟩ := apart
  have far (r : Word × Nat) (mem : r ∈ [(u 2 + 8#64, 24), (u 10 + 240#64, 16), (i + 24#64, 24),
      (i + 56#64, 8), (v, 32), (s.array, 8 * s.room)]) : Away r (s.map ++ s.marks) :=
    ready.separate.away r mem
  have join {r : Word × Nat} {l l' : List (Word × Nat)} (one : Away r l) (two : Away r l') :
      Away r (l ++ l') := fun t mem => (List.mem_append.mp mem).elim (one t) (two t)
  have part {r q : Word × Nat} {l : List (Word × Nat)} (h : Away r l) (part : Part q r) :
      Away q l := fun t mem x hit other => h t mem x (part x hit) other
  refine (ready.less (rs' := acceptWrites u i v) (l' := []) (by region)
    (fun _ mem => (nomatch mem)) ?_ le_rfl le_rfl).keep (h.lasting ready off off') ?_
  · simp only [Separate, List.append_nil, and_true]
    exact ⟨by region, by region, by region, fun _ mem => (nomatch mem)⟩
  · refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr
      ⟨?_, List.forall_mem_cons.mpr ⟨?_, fun _ mem => (nomatch mem)⟩⟩⟩⟩
    · exact join (by region) (far _ (by simp))
    · exact join (by region) (far _ (by simp))
    · exact join (by region) (part (far (i + 24#64, 24) (by simp)) (by region))
    · exact join (by region) (part (far (v, 32) (by simp)) (by region))

/-- The index as an input. -/
theorem HeadersAt.index (h : HeadersAt G V P S m i v s T H) (still : Still S.I S.start m)
    (shown : Shown G.p.readable 8 (i, 64)) :
    IndexAt G V (S.keep m (s.kept i v)) i s.node s.count where
  shown := shown
  own := (extends_keep still).within h.pointer
  map := ⟨s.map, by rw [(extends_keep still).read h.pointer]; exact h.nodes, fun _ mem =>
    keep_within (List.mem_append_right _ (List.mem_append_left _ mem))⟩

/-- The view as an input. -/
theorem HeadersAt.viewAt (h : HeadersAt G V P S m i v s T H) (still : Still S.I S.start m)
    (shown : Shown G.p.readable 8 (v, 32)) :
    ViewAt G (S.keep m (s.kept i v)) v (s.node (hashKey H)) (T H) := by
  refine (extends_more still still (fun r mem => ⟨r, ?_, .refl⟩) fun _ _ _ _ => rfl).view
    (h.view.at_ still (by region) h.array.toShown)
  simp only [HeaderStore.kept, List.mem_append, List.mem_cons] at mem ⊢
  tauto

/-- The state is the same behind a part that ends with free locks. -/
theorem HeadersAt.stay (h : HeadersAt G V P S m i v s T H) (lib : IndexLibrary G V)
    (still : Still (S.keep m (s.kept i v)).I m heap) (free : readLE heap (i + 40#64) 4 = 0#64)
    (free' : readLE heap v 4 = 0#64) : HeadersAt G V P S heap i v s T H := by
  have same (r : Word × Nat) (mem : r ∈ s.kept i v) : Same r m heap := fun x hit =>
    still x (keep_within mem x hit)
  have pool (r : Word × Nat) (mem : r ∈ s.map ++ s.marks) : Same r m heap :=
    same r (List.mem_append_right _ mem)
  have one : Same (i + 24#64, 16) m heap := same _ (by simp [HeaderStore.kept])
  have two : Same (i + 44#64, 4) m heap := same _ (by simp [HeaderStore.kept])
  have three : Same (i + 56#64, 8) m heap := same _ (by simp [HeaderStore.kept])
  have four : Same (v + 8#64, 24) m heap := same _ (by simp [HeaderStore.kept])
  have five : Same (s.array, 8 * s.room) m heap := same _ (by simp [HeaderStore.kept])
  obtain ⟨state, readers, wait⟩ := h.lock
  exact { h with
    lock := ⟨(one.read (by region)).trans state, by
      simpa only [BitVec.add_assoc, addLiterals] using free, by
      simpa only [BitVec.add_assoc, addLiterals] using (two.read (by region)).trans (by
        simpa only [BitVec.add_assoc, addLiterals] using wait)⟩
    free := free'
    nodes := lib.nodes_same h.nodes fun r mem => pool r (List.mem_append_left _ mem)
    marks := by
      rw [three.read .refl]
      exact lib.marks_same h.marks fun r mem => pool r (List.mem_append_right _ mem)
    view := h.view.same four five }

end BtcLean.Impl.ISA.RV64.Chain
