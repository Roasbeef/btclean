import BtcLean.Impl.ISA.HeapTrail
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.TableAt
import BtcLean.Impl.ISA.RV64.Chain.Since
import BtcLean.Impl.ISA.RV64.Chain.Slices

/-!
  # Calls of functions that own changing memory

  A part of the node, such as its set of coins, owns ranges that differ from call to call. A
  function may return some of its blocks and request others. The caller learns that its own ranges
  keep their bytes, and that they are apart from the new ranges of the callee.

  Checked claims:
  * `copy_part`: a part of a range that keeps its bytes keeps its bytes.
  * `Moved.trans`: steps compose.
  * `Moved.away`: a range of the caller is apart from the new ranges.
  * `Since.moved`: a step with a fixed list of ranges is of this kind.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)

variable {ok : Word → Prop} {H : Heap ok} {rs qs news more gone S : List (Word × Nat)}
  {m mid heap : Memory} {a : Word} {c d n : Nat}

/-- A part of a range has the same bytes if the range has them. -/
theorem copy_part {q s : Word × Nat} (copy : Copy mid heap s.1 s.1 s.2) (part : Part q s) :
    Copy mid heap q.1 q.1 q.2 := fun i lt => by
  obtain ⟨j, less, same⟩ := (part _ (hits_offset lt)).offset
  have := copy j less
  rwa [show s.1 + BitVec.ofNat 64 j = q.1 + BitVec.ofNat 64 i from same] at this

/-- Only the ranges `rs` and bytes that were not in use have changed. The ranges `news` belong to
the callee afterwards. The step costs at most `c` units of the room. -/
structure Moved (H : Heap ok) (rs : List (Word × Nat)) (c : Nat) (m heap : Memory)
    (news : List (Word × Nat)) : Prop extends HeapTrail H rs m heap news where
  /-- The blocks outside the ranges stay. -/
  blocks : ∀ a k, 0 < k → a ≠ 0#64 → H.block m a k → (∀ r ∈ rs, Apart r (a, k)) → H.block heap a k
  /-- The cost. -/
  room : ∀ k, H.room m (k + c) → H.room heap k

/-- Nothing has happened. -/
theorem Moved.refl (own : ∀ b ∈ news, ∃ r ∈ rs, Part b r) : Moved H rs 0 m m news where
  keeps := .refl
  fresh b mem x hit _ := have ⟨r, mem, part⟩ := own b mem; ⟨r, mem, part x hit⟩
  blocks _ _ _ _ live _ := live
  room _ all := all

/-- An address of the caller is outside every range that a later step may change. -/
private theorem Moved.outside (h : Moved H rs c m mid news)
    (inside : ∀ q ∈ qs, ∃ r ∈ rs ++ news, Part q r) {x : Word} (own : H.taken m x)
    (gap : Outside rs x) : Outside qs x := by
  refine outside_iff.mpr fun q mem hit => ?_
  obtain ⟨r, mem', part⟩ := inside q mem
  rcases List.mem_append.mp mem' with mem' | mem'
  · exact outside_iff.mp gap r mem' (part x hit)
  · obtain ⟨r, mem', hit⟩ := h.fresh r mem' x (part x hit) own
    exact outside_iff.mp gap r mem' hit

/-- Two steps in a row. -/
theorem Moved.trans (h : Moved H rs c m mid news) (k : Moved H qs d mid heap more)
    (inside : ∀ q ∈ qs, ∃ r ∈ rs ++ news, Part q r) : Moved H rs (c + d) m heap (more ++ news) where
  toHeapTrail := h.toHeapTrail.trans k.toHeapTrail inside
  blocks a j pos nonzero live gap := by
    refine k.blocks a j pos nonzero (h.blocks a j pos nonzero live gap) fun q mem x hit other => ?_
    refine outside_iff.mp (h.outside inside ?_ (outside_iff.mpr fun r mem hit' => ?_)) q mem hit
    · exact (Heap.block_owned live).hit (r := (a, j)) other
    · exact gap r mem x hit' other
  room j all := k.room j (h.room _ (by rwa [Nat.add_assoc, Nat.add_comm d]))

/-- A step that costs less. -/
theorem Moved.less (h : Moved H rs c m heap news) (le : c ≤ d) : Moved H rs d m heap news :=
  { h with room := fun k all => h.room k (room_fewer (n := d - c) (by
      rwa [Nat.add_assoc, Nat.add_sub_cancel' le])) }

/-- The new ranges may be larger than listed, and some may be left out. -/
theorem Moved.owns (h : Moved H rs c m heap news) (inside : ∀ q ∈ more, ∃ r ∈ news, Part q r) :
    Moved H rs c m heap more :=
  { h with fresh := fun b mem x hit own =>
      have ⟨r, mem, part⟩ := inside b mem
      h.fresh r mem x (part x hit) own }

/-- The step may be described with larger ranges. -/
theorem Moved.parts (h : Moved H qs c m heap news) (inside : ∀ q ∈ qs, ∃ r ∈ rs, Part q r) :
    Moved H rs c m heap news where
  toHeapTrail := h.toHeapTrail.parts inside
  blocks a k pos nonzero live gap := h.blocks a k pos nonzero live fun q mem =>
    have ⟨r, mem, part⟩ := inside q mem
    (gap r mem).mono part
  room := h.room

/-- A range of the caller is apart from the new ranges. -/
theorem Moved.away (h : Moved H rs c m heap news) (own : H.Owned m a n)
    (gap : ∀ r ∈ rs, Apart r (a, n)) : ∀ b ∈ news, Apart b (a, n) := fun b mem x hit other =>
  have ⟨r, mem, hit'⟩ := h.fresh b mem x hit (own.hit (r := (a, n)) other)
  gap r mem x hit' other

/-- It stays in use. -/
theorem Moved.owned (h : Moved H rs c m heap news) (own : H.Owned m a n)
    (gap : ∀ r ∈ rs, Apart r (a, n)) : H.Owned heap a n :=
  h.keeps.owned own fun r mem => (gap r mem).reads

/-- It keeps its bytes. -/
theorem Moved.copy (h : Moved H rs c m heap news) (own : H.Owned m a n)
    (gap : ∀ r ∈ rs, Apart r (a, n)) : Copy m heap a a n := fun _ lt =>
  h.keeps.byte own (fun r mem => (gap r mem).reads) lt

/-- A step with a fixed list of ranges. The new ranges are parts of old ones, or they were not in
use. -/
theorem Since.moved (h : Since H gone S c m heap) (some : ∀ b ∈ gone, 0 < b.2)
    (inside : ∀ q ∈ gone ++ S, ∃ r ∈ rs, Part q r)
    (fresh : ∀ b ∈ news, (∃ r ∈ rs, Part b r) ∨ Unused H m b) : Moved H rs c m heap news where
  keeps := h.keeps.parts inside
  fresh b mem x hit own := by
    rcases fresh b mem with ⟨r, mem, part⟩ | new
    · exact ⟨r, mem, part x hit⟩
    · exact absurd own (new x hit)
  blocks a k pos nonzero live gap := h.blocks a k pos nonzero live fun b mem same => by
    obtain ⟨r, mem', part⟩ := inside b (List.mem_append_left _ mem)
    have hit : Hits b a := by
      rw [Hits, same, BitVec.sub_self]
      exact some b mem
    refine gap r mem' a (part a hit) ?_
    rw [Hits, BitVec.sub_self]
    exact pos
  room := h.room

end BtcLean.Impl.ISA.RV64.Chain
