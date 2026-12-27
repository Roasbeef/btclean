import BtcLean.Impl.ISA.RV64.Chain.HeadersKeep
import BtcLean.Impl.ISA.X86.Chain.AcceptState
import BtcLean.Impl.ISA.X86.Chain.Go.Freeze
import BtcLean.Impl.ISA.X86.Chain.Go.IndexLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.PoolCall

/-!
  # The block index and the header chain of btcd in memory on x86-64

  The state in memory is the same notion as on RV64. The first part of
  maybeAcceptBlockHeader only reads the block index and the view of the header
  chain. So they are inputs of this part, except for two counters in the locks.

  Checked claims:
  * `headers_same`: writes elsewhere keep the state.
  * `headers_lasting`, `headers_ready`: the ranges can become inputs, and the first
    part writes to none of them.
  * `headers_stay`: the state is the same behind a part that ends with free
    locks.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.RV64.Chain (HeaderStore HeadersAt)
open BtcLean.Impl.ISA.RV64.Go (Given IndexView Lasting Off keep_within)
open BtcLean.Consensus
open Wide Go

variable {G : Program} {V : IndexView} {P : HeaderChainParams} {S : Given} {m m' : Memory}
  {i v : Word} {s : HeaderStore} {T : Hash256 → List BlockHeader} {H : Hash256}
  {u : Nat → Word} {depth cost : Nat}

/-- The ranges that the function writes itself, except for its frame. The maps of
the index are not listed here, because the function does not know their ranges. -/
abbrev acceptRanges (u : Nat → Word) (i v p : Word) (cap : Nat) : List (Word × Nat) :=
  [(u 4 + 8#64, 24), (u 0 + 240#64, 16), (i + 24#64, 24), (i + 56#64, 8), (v, 32), (p, 8 * cap)]

/-- Writes elsewhere keep the state. The lock of the view is free again. -/
theorem headers_same (h : HeadersAt G.base V P S m i v s T H) (lib : IndexLibrary G V)
    (one : Same (i + 24#64, 24) m m') (two : Same (i + 56#64, 8) m m')
    (three : Same (v + 8#64, 24) m m') (free : readLE m' v 4 = 0#64)
    (four : ∀ r ∈ s.ranges, Same r m m') : HeadersAt G.base V P S m' i v s T H :=
  { h with
    lock := h.lock.same one
    free := free
    nodes := lib.nodes_same h.nodes fun r mem => four r (.tail _ (List.mem_append_left _ mem))
    marks := by
      rw [two.read .refl]
      exact lib.marks_same h.marks fun r mem => four r (.tail _ (List.mem_append_right _ mem))
    view := h.view.same three (four _ (.head _)) }

/-- The ranges that the first part only reads can become inputs. -/
theorem headers_lasting (h : HeadersAt G.base V P S m i v s T H)
    (ready : Ready G S u m (acceptRanges u i v s.array s.room) (s.map ++ s.marks) depth cost)
    (off : Off G.base (i, 64)) (off' : Off G.base (v, 32)) :
    ∀ r ∈ s.kept i v, Lasting G.base m r := by
  have low := ready.held
  refine List.forall_mem_append.mpr ⟨?_, fun r mem =>
    (h.off r (.tail _ mem)).lasting (ready.shown r mem)⟩
  have lock : Lasting G.base m (i + 24#64, 24) :=
    (off.part (by region)).lasting (low _ (by simp))
  have view : Lasting G.base m (v, 32) := off'.lasting (low _ (by simp))
  have dirty : Lasting G.base m (i + 56#64, 8) := (off.part (by region)).lasting (low _ (by simp))
  have array : Lasting G.base m (s.array, 8 * s.room) :=
    (h.off _ (.head _)).lasting (low _ (by simp))
  exact List.forall_mem_cons.mpr ⟨lock.part (by region), List.forall_mem_cons.mpr
    ⟨lock.part (by region), List.forall_mem_cons.mpr ⟨dirty, List.forall_mem_cons.mpr
      ⟨view.part (by region), List.forall_mem_cons.mpr ⟨array, fun _ mem => (nomatch mem)⟩⟩⟩⟩⟩

/-- The first part writes to none of them. -/
theorem headers_ready (h : HeadersAt G.base V P S m i v s T H)
    (ready : Ready G S u m (acceptRanges u i v s.array s.room) (s.map ++ s.marks) depth cost)
    (off : Off G.base (i, 64)) (off' : Off G.base (v, 32)) :
    Ready G (S.keep m (s.kept i v)) u m (acceptWrites u i v) [] depth cost := by
  have apart := (ready.known (l := [])).separate
  simp only [RV64.Go.Separate, List.append_nil, and_true] at apart
  obtain ⟨b₀, b₁, b₂, b₃, b₄, -⟩ := apart
  have lasting := headers_lasting h ready off off'
  have clear := ready.clear
  have sub : Covered (acceptWrites u i v) (acceptRanges u i v s.array s.room) := by region
  have far (r : Word × Nat) (mem : r ∈ acceptRanges u i v s.array s.room) :
      Away r (s.map ++ s.marks) := ready.separate.away r mem
  have join {r : Word × Nat} {l l' : List (Word × Nat)} (one : Away r l) (two : Away r l') :
      Away r (l ++ l') := fun t mem => (List.mem_append.mp mem).elim (one t) (two t)
  have part {r q : Word × Nat} {l : List (Word × Nat)} (h : Away r l) (part : Part q r) :
      Away q l := fun t mem x hit other => h t mem x (part x hit) other
  have away : ∀ r ∈ acceptWrites u i v, Away r (s.kept i v) := by
    refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr
      ⟨?_, List.forall_mem_cons.mpr ⟨?_, fun _ mem => (nomatch mem)⟩⟩⟩⟩
    · exact join (by region) (far _ (by simp))
    · exact join (by region) (far _ (by simp))
    · exact join (by region) (part (far (i + 24#64, 24) (by simp)) (by region))
    · exact join (by region) (part (far (v, 32) (by simp)) (by region))
  exact {
    link := ready.link
    high := ready.high
    clear := by region
    forward := ready.forward
    zero := ready.zero
    thread := ready.thread
    world := ready.world.keep lasting
    stack := ready.stack.keep ready.world
    able := fun r mem => by
      obtain ⟨q, one, part⟩ := sub r mem
      exact ((ready.able q one).part part).keep (away r mem)
    held := fun r mem => by
      obtain ⟨q, one, part⟩ := sub r mem
      exact (ready.held q one).part part
    shown := fun _ mem => nomatch mem
    separate := by
      simp only [RV64.Go.Separate, List.append_nil, and_true]
      exact ⟨by region, by region, by region, fun _ mem => (nomatch mem)⟩
    room := ready.room }

/-- The state is the same behind a part that ends with free locks. -/
theorem headers_stay {heap : Memory} (h : HeadersAt G.base V P S m i v s T H)
    (lib : IndexLibrary G V)
    (still : Still (S.keep m (s.kept i v)).I m heap) (free : readLE heap (i + 40#64) 4 = 0#64)
    (free' : readLE heap v 4 = 0#64) : HeadersAt G.base V P S heap i v s T H := by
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

end BtcLean.Impl.ISA.X86.Chain
