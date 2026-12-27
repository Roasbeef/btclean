import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheAt

/-!
# The first state of a coin cache

The constructor of `CCoinsViewCache` leaves an empty table with one bucket inside the object,
an empty ring, and a memory pool with one chunk and one node in its list of chunks. The premises
name only the words that the constructor writes and the two blocks from the allocator. So the
model of the cache holds for a state that the binary can reach.

Checked claims:

* `PoolAt.first`: a pool with one chunk and no cells in use.
* `CacheAt.start`: this state is a cache without entries.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- A cache without entries. The pool has the chunk `c` and the node `g` for it. -/
def CacheShape.start (v k0 k1 c g : Word) : CacheShape where
  k0 := k0
  k1 := k1
  array := v + 440#64
  count := 1
  entries := []
  ring := []
  extra := []
  pool := v + 56#64
  free := []
  rest := (c, 262144)
  links := [(g, 24)]
  chunks := [(c, 262144)]

variable {p : Permissions} {H : Heap (Data p)} {v P k0 k1 c g : Word} {m : Memory}

/-- The pool of a new cache. All of its chunk is unused, and its lists of free cells are empty. -/
theorem PoolAt.first (object : Owned p.readable p.writable 8 (P, 200)) (taken : H.Owned m P 200)
    (chunk : Owned p.readable p.writable 8 (c, 262144) ∧ H.block m c 262144 ∧ c ≠ 0#64)
    (node : Owned p.readable p.writable 8 (g, 24) ∧ H.block m g 24 ∧ g ≠ 0#64)
    (offChunk : Apart (P, 200) (c, 262144)) (offNode : Apart (P, 200) (g, 24))
    (blocks : Apart (g, 24) (c, 262144))
    (size : readLE m P 8 = 262144#64) (last : readLE m (P + 16#64) 8 = g)
    (lists : ∀ i < 19, readLE m (P + BitVec.ofNat 64 (32 + 8 * i)) 8 = 0#64)
    (first : readLE m (P + 184#64) 8 = c) (limit : readLE m (P + 192#64) 8 = c + 262144#64) :
    PoolAt p H P [] [] (c, 262144) [(g, 24)] [(c, 262144)] m where
  object := object
  taken := taken
  size := size
  lists := lists
  sizes := by simp
  whole := by simp
  short := le_rfl
  inside := fun f mem => ⟨_, .head _, 0, rfl, by
    rw [List.mem_singleton.mp mem]; simp, by rw [List.mem_singleton.mp mem]; simp⟩
  apart := by simp
  blocks := fun f mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨node.1, node.2.1, node.2.2, by simp⟩
    · rw [List.mem_singleton.mp mem]
      exact ⟨chunk.1, chunk.2.1, chunk.2.2, by simp⟩
  tail := .inr (last ▸ .head _)
  parts := by simpa [poolParts] using ⟨⟨offNode, offChunk⟩, blocks⟩
  start := first
  stop := limit

/-- The state after the constructor is a cache without entries. The object of the pool is at
offset 56 of the cache, and its 19 lists of free cells are empty. -/
theorem CacheAt.start (object : Owned p.readable p.writable 8 (v, 456)) (taken : H.Owned m v 456)
    (chunk : Owned p.readable p.writable 8 (c, 262144) ∧ H.block m c 262144 ∧ c ≠ 0#64)
    (node : Owned p.readable p.writable 8 (g, 24) ∧ H.block m g 24 ∧ g ≠ 0#64)
    (offChunk : Apart (v, 456) (c, 262144)) (offNode : Apart (v, 456) (g, 24))
    (blocks : Apart (g, 24) (c, 262144))
    (size : readLE m (v + 56#64) 8 = 262144#64) (last : readLE m (v + 72#64) 8 = g)
    (lists : ∀ i < 19, readLE m (v + BitVec.ofNat 64 (88 + 8 * i)) 8 = 0#64)
    (first : readLE m (v + 240#64) 8 = c) (limit : readLE m (v + 248#64) 8 = c + 262144#64)
    (prev : readLE m (v + 296#64) 8 = v + 256#64) (next : readLE m (v + 304#64) 8 = v + 256#64)
    (key0 : readLE m (v + 368#64) 8 = k0) (key1 : readLE m (v + 376#64) 8 = k1)
    (pool : readLE m (v + 384#64) 8 = v + 56#64) (array : readLE m (v + 392#64) 8 = v + 440#64)
    (count : readLE m (v + 400#64) 8 = 1#64) (front : readLE m (v + 408#64) 8 = 0#64)
    (number : readLE m (v + 416#64) 8 = 0#64) (factor : readLE m (v + 424#64) 4 = 1065353216#64)
    (bucket : readLE m (v + 440#64) 8 = 0#64) :
    CacheAt p H v (.start v k0 k1 c g) m where
  object := object
  taken := taken
  k0 := key0
  k1 := key1
  pool := pool
  place := rfl
  array := array
  count := count
  size := number
  factor := factor
  some := Nat.one_pos
  few := Nat.one_le_two_pow
  less := Nat.zero_le _
  owned := show Owned p.readable p.writable 8 (v + 440#64, 8) by region
  held := .inl ⟨rfl, rfl⟩
  row := by
    refine ⟨fun _ => 0, ⟨front, [], rfl, List.nodup_nil, trivial, fun i lt _ => ?_⟩,
      fun e mem => nomatch mem⟩
    obtain rfl : i = 0 := Nat.lt_one_iff.mp lt
    change readLE m (v + 440#64 + BitVec.ofNat 64 (8 * 0)) 8 = 0#64
    rwa [Nat.mul_zero, BitVec.add_zero]
  entries := fun e mem => nomatch mem
  distinct := List.nodup_nil
  ring := by
    constructor
    · rw [nextLink, BitVec.add_assoc]
      exact next
    · rw [lastLink, BitVec.add_assoc]
      exact prev
  once := List.nodup_nil
  ringed := by simp [CacheShape.start]
  pooled := by
    have part : Part (v + 56#64, 200) (v, 456) := part_slice (o := 56) (by omega)
    change PoolAt p H (v + 56#64) [] [] (c, 262144) [(g, 24)] [(c, 262144)] m
    refine PoolAt.first (by region) (taken_part taken part) chunk node (offChunk.mono part)
      (offNode.mono part) blocks size ?_ (fun i lt => ?_) ?_ ?_
    · simpa [BitVec.add_assoc] using last
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 56 + (32 + 8 * i) = 88 + 8 * i by omega]
      exact lists i lt
    · simpa [BitVec.add_assoc] using first
    · simpa [BitVec.add_assoc] using limit
  apart := by
    change [(v, 456), (g, 24), (c, 262144)].Pairwise Apart
    simpa using ⟨⟨offNode, offChunk⟩, blocks⟩

end BtcLean.Impl.ISA.RV64.Chain
