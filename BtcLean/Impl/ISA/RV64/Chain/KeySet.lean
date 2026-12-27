import BtcLean.Impl.ISA.RV64.Chain.KeyOrder
import BtcLean.Impl.ISA.RV64.Chain.Since
import BtcLean.Impl.ISA.RV64.Chain.TreeLibrary

/-!
  # A set of outpoints in memory

  A `std::set<COutPoint>` is a tree of blocks with 72 bytes. The first 32 bytes
  of a block are its links. The outpoint follows: the hash at offset 32 and the
  number of the output at offset 64.

  Checked claims:
  * `SetAt.since`: the set survives a step that changes other memory in use.
  * `SetAt.apart`: the nodes are apart from everything that was in use before the
    set was made.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {m1 m heap : Memory} {a h x : Word}
  {t : Shape} {key : Word → OutPoint} {k : OutPoint} {c : Nat} {S : List (Word × Nat)}

/-- The bytes of the outpoint `k` are at `a`. -/
structure Holds (a : Word) (k : OutPoint) (m : Memory) : Prop where
  /-- The hash. -/
  txid : Spells a k.txid.bytes m
  /-- The number. -/
  vout : readLE m (a + 32#64) 4 = k.vout.toBitVec.setWidth 64

/-- The outpoint survives if its bytes do. -/
theorem Holds.copied (h : Holds a k m) (copy : Copy m heap a a 36) : Holds a k heap := by
  refine ⟨fun i lt => ?_, ?_⟩
  · have := k.txid.length_val
    exact (copy i (by rw [Hash256.bytes, this] at lt; omega)).trans (h.txid i lt)
  · rw [show readLE heap (a + 32#64) 4 = readLE m (a + 32#64) 4 by rv_fact]
    exact h.vout

/-- The set with the header `h`. Its nodes form the tree `t` and hold the outpoints
`key`. Their blocks were not in use in the memory `m1`. -/
structure SetAt (p : Permissions) (H : Heap (Data p)) (h : Word) (t : Shape)
    (key : Word → OutPoint) (m1 m : Memory) : Prop where
  /-- The program may use the header and the number of nodes. -/
  object : Owned p.readable p.writable 8 (h, 40)
  /-- The object was in use. -/
  taken : H.Owned m1 h 40
  /-- The links. -/
  tree : SetHeader m h t
  /-- The program may use the nodes. -/
  own : ∀ x ∈ t.list, Owned p.readable p.writable 8 (x, 72)
  /-- Each node is a block. -/
  live : ∀ x ∈ t.list, H.block m x 72
  /-- The blocks are new. -/
  new : ∀ x ∈ t.list, Unused H m1 (x, 72)
  /-- The blocks are apart. -/
  apart : t.list.Pairwise fun x y => Apart (x, 72) (y, 72)
  /-- The outpoints. -/
  holds : ∀ x ∈ t.list, Holds (x + 32#64) (key x) m
  /-- They are in order. -/
  sorted : t.list.Pairwise fun x y => keyOf (key x) < keyOf (key y)

/-- The nodes are apart from everything that was in use. -/
theorem SetAt.gap {n : Nat} (s : SetAt p H h t key m1 m) (own : H.Owned m1 a n)
    (mem : x ∈ t.list) : Apart (a, n) (x, 72) := ((s.new x mem).apart own).symm

/-- The set survives a step that changes other memory in use. -/
theorem SetAt.since (s : SetAt p H h t key m1 m) (mine : H.Owned m h 40)
    (step : Since H [] S c m heap) (own : ∀ q ∈ S, H.Owned m1 q.1 q.2)
    (gap : ∀ q ∈ S, Apart q (h, 40)) : SetAt p H h t key m1 heap := by
  have node (x : Word) (mem : x ∈ t.list) : Copy m heap x x 72 := fun i lt =>
    step.keeps.byte (H.inside m x 72 (s.live x mem))
      (fun q made => (s.gap (own q (by simpa using made)) mem).reads) lt
  refine { s with
    tree := s.tree.copied ?_ fun x mem i lt => node x mem i (by omega)
    live := fun x mem => ?_
    holds := fun x mem => (s.holds x mem).copied ?_ }
  · have := step.copy mine gap
    exact fun i lt => this i (by omega)
  · exact step.blocks x 72 (by decide) (s.tree.tree.nonzero x mem) (s.live x mem) (by simp)
  · exact copy_slice (o := 32) (node x mem) (by decide)

end BtcLean.Impl.ISA.RV64.Chain
