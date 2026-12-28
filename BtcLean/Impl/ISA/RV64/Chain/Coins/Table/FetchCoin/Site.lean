import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheHolds
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.FrameHeld

/-!
# A call of `FetchCoin` of a coin cache

The function looks for an outpoint in the cache and asks the view below if the cache has no entry
for it. The function has a frame of 96 bytes. The view below gets the `k` bytes of stack under
the frame.

Checked claims:

* `below_part`, `below_owned`: smaller pieces of the stack.
* `below_apart`: a piece of the stack is apart from the frame above it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The stack of `n` bytes below the address `a`. -/
abbrev stackBelow (a : Word) (n : Nat) : Word × Nat := (a - BitVec.ofNat 64 n, n)

/-- A call of `FetchCoin` for the cache at `v` and the outpoint `o`. -/
structure FetchSite (p : Permissions) (lib : Library) (H : Heap (Data p)) (B : CoinBase p H)
    (v : Word) (coins : UtxoSet) (s : CacheShape) (w : Word) (under : UtxoSet)
    (G : List (Word × Nat)) (o : OutPoint) (k : Nat) (cell : Word) (r : Nat → Word)
    (m : Memory) : Prop where
  /-- The code and the libraries. -/
  setting : CoinSetting p lib H cell m
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (stackBelow (r 2) (k + 96))
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - BitVec.ofNat 64 (k + 96)) (k + 96)
  /-- The functions of the table need this much. -/
  deep : 4352 ≤ k
  /-- The stack pointer stays aligned. -/
  round : k % 16 = 0
  /-- The cache. -/
  holds : CacheHolds p H coreRV64CacheSlots B v coins s w under G m
  /-- The cache and the view below are not on the stack. -/
  off : ∀ f ∈ s.ranges v ++ G, Apart f (stackBelow (r 2) (k + 96))
  /-- The address of the cache. -/
  view : r 10 = v
  /-- The outpoint. -/
  point : OutPointAt p (r 11) o m
  /-- The call does not change the outpoint. -/
  still : Fixed p.writable (r 11, 36) ∨ H.Owned m (r 11) 36 ∧
    ∀ q ∈ s.ranges v ++ G ++ [stackBelow (r 2) (k + 96)], Apart q (r 11, 36)
  /-- There is room for one coin. -/
  room : ∃ j, cacheRoom B v m (j + (B.cost + 7))

/-- The frame of `FetchCoin` has 96 bytes and eight registers. -/
abbrev fetchSaves : List (Nat × Nat) :=
  [(8, 1), (16, 8), (24, 9), (32, 18), (40, 19), (48, 20), (56, 21), (64, 22)]

/-- The registers that the function does not use. -/
abbrev fetchSame : List Nat := [3, 4, 23, 24, 25, 26, 27]

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {B : CoinBase p H} {v w a : Word}
  {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)} {o : OutPoint} {k i j n : Nat}
  {cell : Word} {r : Nat → Word} {m : Memory}

/-- The address of a smaller piece of the stack. -/
theorem below_eq (fit : i + j ≤ n) : a - BitVec.ofNat 64 i - BitVec.ofNat 64 j =
    a - BitVec.ofNat 64 n + BitVec.ofNat 64 (n - (i + j)) := by
  have sum : BitVec.ofNat 64 n = BitVec.ofNat 64 i + BitVec.ofNat 64 j +
      BitVec.ofNat 64 (n - (i + j)) := by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_sub_cancel' fit]
  rw [sum]
  generalize BitVec.ofNat 64 (n - (i + j)) = z
  generalize BitVec.ofNat 64 i = x
  generalize BitVec.ofNat 64 j = y
  bv_omega

/-- A smaller piece of the stack at a lower address. -/
theorem below_part (fit : i + j ≤ n) :
    Part (stackBelow (a - BitVec.ofNat 64 i) j) (stackBelow a n) := by
  rw [stackBelow, below_eq fit]
  exact part_slice (by omega)

/-- The program may use the piece. -/
theorem below_owned (own : Owned p.readable p.writable 16 (stackBelow a n)) (fit : i + j ≤ n)
    (round : (n - (i + j)) % 16 = 0) :
    Owned p.readable p.writable 16 (stackBelow (a - BitVec.ofNat 64 i) j) := by
  have aligned := own.aligned
  rw [stackBelow, below_eq fit]
  have part := owned_slice own (o := n - (i + j)) (k := j) (by omega)
  refine ⟨⟨?_, part.read⟩, part.write⟩
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at aligned ⊢
  omega

/-- The upper end of the stack. -/
theorem below_head (fit : j ≤ n) : Part (stackBelow a j) (stackBelow a n) := by
  have := below_part (a := a) (i := 0) (j := j) (n := n) (by omega)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at this

/-- The lower part of the stack is enough. -/
theorem below_less {n k : Nat} (own : Owned p.readable p.writable 16 (stackBelow a n))
    (fit : k ≤ n) (round : (n - k) % 16 = 0) :
    Owned p.readable p.writable 16 (stackBelow a k) := by
  have := below_owned own (i := 0) (j := k) (by omega) (by omega)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at this

/-- A piece of the stack is apart from the frame above it. -/
theorem below_apart (fit : j + n ≤ 2 ^ 64) : Apart (stackBelow a j) (a, n) := by
  have := slice_apart (a := a - BitVec.ofNat 64 j) (o := 0) (k := j) (q := j) (j := n) (by omega)
    (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.sub_add_cancel] at this
  exact this.symm

/-- Writable memory is apart from memory that the program never writes. -/
theorem fixed_apart {q c : Word × Nat} {al : Nat} (own : Owned p.readable p.writable al q)
    (fixed : Fixed p.writable c) : Apart q c := fun y hit other => by
  obtain ⟨i, lt, rfl⟩ := Hits.offset hit
  exact fixed _ other (own.write.2 i lt)

end BtcLean.Impl.ISA.RV64.Chain
