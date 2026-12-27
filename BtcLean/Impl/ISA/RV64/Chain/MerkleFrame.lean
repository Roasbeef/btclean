import BtcLean.Impl.ISA.RV64.Chain.GrowHashes
import BtcLean.Impl.ISA.RV64.Chain.MerkleFrame.Level
import BtcLean.Impl.ISA.RV64.Chain.MerkleFrame.RootSaved
import BtcLean.Impl.ISA.RV64.Chain.MerkleFrame.RootSite
import BtcLean.Impl.ISA.RV64.Chain.MerkleFrame.Row

/-!
  # The state of Core's merkle computation on RV64

  `ComputeMerkleRoot` turns a vector of hashes into the next level of the tree
  until one hash is left. It works in the vector's own block. If the number of
  hashes is odd, it appends the last one again, which may take a new block.

  Checked claims:
  * `Level.changes`: the state survives changes that the function makes itself.
  * `Level.grow`: it survives the move to a new block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell v b a : Word} {n cap k : Nat}
  {m mid heap out : Memory} {r u : Nat → Word} {xs ys : List Hash256}

/-- The block of a level is apart from every other range that was in use. -/
theorem Level.apart {c : Word} {size : Nat} (h : Level p H v b n cap r m c size xs heap)
    (own : H.Owned m a k) (gap : Apart (b, 32 * cap) (a, k)) : Apart (c, 32 * size) (a, k) :=
  fun x hit other => gap x (h.from_ x hit (own.hit (r := (a, k)) other)) other

/-- The function may change its stack, the object and the block. -/
theorem Level.changes {c : Word} {size : Nat} (h : Level p H v b n cap r m c size xs heap)
    (new : Changes [(v, 24), (c, 32 * size), (r 2 - 4320#64, 4320)] heap out)
    (first : readLE out v 8 = c)
    (last : readLE out (v + 8#64) 8 = c + BitVec.ofNat 64 (32 * ys.length))
    (full : readLE out (v + 16#64) 8 = c + BitVec.ofNat 64 (32 * size)) (row : Hashes c ys out)
    (fit : ys.length ≤ size) (short : 32 * ys.length ≤ largeLimit)
    (spare : ys.length % 2 = 1 → ys.length < size ∨ ys.length = n ∧ xs.length = n) :
    Level p H v b n cap r m c size ys out := by
  have own : ∀ q ∈ [(v, 24), (c, 32 * size), (r 2 - 4320#64, 4320)], H.Owned heap q.1 q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨h.vector, ?_, h.stack⟩
    rcases Nat.eq_zero_or_pos size with rfl | pos
    · exact fun i lt => absurd lt (by omega)
    · exact Heap.block_owned (h.row.live pos).2
  obtain ⟨taken, block, room'⟩ := Heap.same new own
  refine ⟨⟨first, last, full, h.row.own, h.row.wrap, fun pos =>
    ⟨(h.row.live pos).1, block ▸ (h.row.live pos).2⟩, fit, row⟩, h.from_,
    fun i lt => taken ▸ h.stack i lt, fun i lt => taken ▸ h.vector i lt, fun x own' gap => ?_,
    fun a k live ne => block ▸ h.blocks a k live ne, fun k all => room' ▸ h.room k all, ?_,
    short, h.same⟩
  · have old := h.keeps x own' gap
    refine ⟨(new x fun q mem => ?_).trans old.1, taken ▸ old.2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact gap _ (.head _)
    · refine Nat.not_lt.mp fun hit => ?_
      exact absurd (h.from_ x hit own') (Nat.not_lt.mpr (gap _ (.tail _ (.head _))))
    · exact gap _ (.tail _ (.tail _ (.head _)))
  · intro odd
    rcases spare odd with less | ⟨now, before⟩
    · exact .inl less
    · refine (h.spare (by omega)).imp (fun less => ?_) fun old =>
        ⟨now, old.2.1, fun k all => room' ▸ old.2.2 k all⟩
      omega

/-- A row with one more hash. -/
theorem hashes_append {c : Word} {x : Hash256} (old : Hashes c xs m)
    (new : Spells (c + BitVec.ofNat 64 (32 * xs.length)) x.bytes m) : Hashes c (xs ++ [x]) m := by
  intro i lt
  rw [List.length_append, List.length_singleton] at lt
  rcases Nat.lt_or_ge i xs.length with low | high
  · have := old i low
    rwa [List.getElem_append_left low]
  · obtain rfl : i = xs.length := by omega
    simpa using new

/-- Equal bytes spell the same text. -/
theorem spells_copy {c d : Word} {bytes : List UInt8} (h : Spells d bytes m)
    (copy : Copy m heap c d bytes.length) : Spells c bytes heap := fun i lt =>
  (copy i lt).trans (h i lt)

/-- A copied row. -/
theorem hashes_copy {c d : Word} (h : Hashes d xs m) (copy : Copy m heap c d (32 * xs.length)) :
    Hashes c xs heap := fun i lt => by
  have size : xs[i].bytes.length = 32 := xs[i].length_val
  refine spells_copy (h i lt) ?_
  rw [size]
  exact copy_slice copy (by omega)

/-- The move to a block of twice the size. The new hash was at the end of the
row. -/
theorem Level.grow {c d : Word} {size : Nat} {q : Nat → Word}
    (h : Level p H v b n cap r m c size xs heap) (odd : xs.length % 2 = 1)
    (some : 1 < xs.length) (full : ¬xs.length < size)
    (done : Appended H v c d xs.length q heap out)
    (keeps : H.Keeps [(v, 24), (c, 32 * size), (r 2 - 112#64 - 4208#64, 4208)] heap out)
    (q2 : q 2 = r 2 - 112#64) (q12 : q 12 = c + BitVec.ofNat 64 (32 * (xs.length - 1)))
    (site : RootSite p H v b n cap r m)
    (offStack : Apart (c, 32 * size) (r 2 - 4320#64, 4320)) :
    Level p H v b n cap r m d (2 * xs.length) (xs ++ [xs[xs.length - 1]]) out := by
  obtain ⟨own, wrap, nonzero, live, free, first, last, third, copied, added, stack, vector, blocks,
    room⟩ := done
  rw [q2] at stack
  have part : Part (r 2 - 112#64 - 4208#64, 4208) (r 2 - 4320#64, 4320) := by region
  have double : 32 * (2 * xs.length) = 64 * xs.length := by omega
  obtain less | ⟨now, rfl, before⟩ := h.spare odd
  · exact absurd less full
  have inUse (x : Word) (old : H.taken m x) (gap : ¬Hits (c, 32 * cap) x) : H.taken heap x := by
    by_cases one : Hits (v, 24) x
    · exact h.vector.hit (r := (v, 24)) one
    by_cases two : Hits (r 2 - 4320#64, 4320) x
    · exact h.stack.hit (r := (r 2 - 4320#64, 4320)) two
    refine (h.keeps x old (outside_iff.mpr fun q mem => ?_)).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> assumption
  refine ⟨⟨first, by simpa using last, by rw [double]; exact third, by rw [double]; exact own,
    by rw [double]; exact wrap, fun _ => ⟨nonzero, by rw [double]; exact live⟩, by simp; omega,
    hashes_append (hashes_copy h.row.row copied) ?_⟩, fun x hit old => ?_, fun i lt => ?_, vector,
    fun x own gap => ?_, fun a k live ne => ?_, fun k all => ?_, fun _ => .inl (by simp; omega),
    (by simp; omega : 32 * (xs ++ [xs[xs.length - 1]]).length ≤ 64 * n).trans site.small,
    fun none => absurd none (by omega)⟩
  · have := h.row.row (xs.length - 1) (by omega)
    refine spells_copy this ?_
    rw [Hash256.bytes, Hash256.length_val]
    rwa [q12] at added
  · by_contra gap
    exact free x (by rwa [double] at hit) (inUse x old gap)
  · by_cases mine : Hits (r 2 - 112#64 - 4208#64, 4208) (r 2 - 4320#64 + word i)
    · exact stack.hit (r := (r 2 - 112#64 - 4208#64, 4208)) mine
    refine (keeps _ (h.stack i lt) (outside_iff.mpr fun q mem hit => ?_)).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact site.one _ (hits_offset lt) hit
    · exact offStack _ hit (hits_offset lt)
    · exact mine hit
  · have old := h.keeps x own gap
    refine ⟨(keeps x old.2 ?_).1.trans old.1, (keeps x old.2 ?_).2⟩ <;>
    · refine outside_iff.mpr fun q mem hit => ?_
      have gap := outside_iff.mp gap
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact gap _ (.head _) hit
      · exact gap _ (.tail _ (.head _)) (h.from_ x hit own)
      · exact gap _ (.tail _ (.tail _ (.head _))) (part x hit)
  · exact blocks a k (h.blocks a k live ne) ne
  · exact room k (before _ (now ▸ all))

/-- A row outside the changed ranges. -/
theorem hashes_keep {c : Word} {rs : List (Word × Nat)} (h : Hashes c xs heap)
    (new : Changes rs heap out) (gap : ∀ r ∈ rs, Apart r (c, 32 * xs.length)) :
    Hashes c xs out := hashes_copy h (changes_copy new gap)

/-- The functions that this one calls change its stack only. -/
theorem Level.quiet {c : Word} {size : Nat} (h : Level p H v b n cap r m c size xs heap)
    (site : RootSite p H v b n cap r m) (new : Changes [(a, k)] heap out)
    (part : Part (a, k) (r 2 - 4320#64, 4320)) : Level p H v b n cap r m c size xs out := by
  have offRow : Apart (a, k) (c, 32 * size) :=
    (h.apart site.stackTaken site.two.symm).symm.mono part
  have offVector : Apart (a, k) (v, 24) := site.one.mono part
  have object := site.vector
  refine h.changes (changes_parts new ?_) ?_ ?_ ?_ (hashes_keep h.row.row new ?_) h.row.fit h.short
    (fun odd => (h.spare odd).imp_right fun old => ⟨old.1, old.1⟩)
  · simpa using .inr (.inr part)
  · rw [← h.row.first]
    rv_fact
  · rw [← h.row.last]
    rv_fact
  · rw [← h.row.full]
    rv_fact
  · simpa using offRow.mono_right (.head (by have := h.row.fit; omega))

/-- The frame survives a call that keeps its bytes. -/
theorem RootSaved.copied (h : RootSaved p lib cell r mid) (host : Host p lib cell heap)
    (code : Linked p CoreBlockRV64.image heap)
    (frame : Copy mid heap (r 2 - 112#64) (r 2 - 112#64) 112)
    (guard : Copy mid heap cell cell 8) : RootSaved p lib cell r heap := by
  obtain ⟨_, _, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, sg⟩ := h
  constructor <;> rv_fact

/-- The frame survives changes elsewhere. -/
theorem RootSaved.changed {rs : List (Word × Nat)} (h : RootSaved p lib cell r mid)
    (changes : Changes rs mid heap) (host : Host p lib cell heap)
    (code : Linked p CoreBlockRV64.image heap) (frame : ∀ q ∈ rs, Apart q (r 2 - 112#64, 112))
    (guard : ∀ q ∈ rs, Apart q (cell, 8)) : RootSaved p lib cell r heap :=
  h.copied host code (changes_copy changes frame) (changes_copy changes guard)

/-- The registers at the start of a round. `f` tells whether two neighbours
were equal so far. -/
structure RootRegs (cell v c : Word) (f : Bool) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 112#64
  /-- The first hash. -/
  u18 : u 18 = c
  /-- The vector. -/
  u19 : u 19 = v
  /-- The flag. -/
  u20 : u 20 = if f then 1#64 else 0#64
  /-- The place of the flag. -/
  u21 : u 21 = r 12
  /-- The place of the result. -/
  u22 : u 22 = r 10
  /-- A constant. -/
  u23 : u 23 = 1#64
  /-- The address of the guard. -/
  u24 : u 24 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 27] u r

end BtcLean.Impl.ISA.RV64.Chain
