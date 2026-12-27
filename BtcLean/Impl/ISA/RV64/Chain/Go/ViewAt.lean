import BtcLean.Impl.ISA.RV64.Chain.Go.Keep

/-!
  # A view of a block chain of btcd in memory

  The structure chainView has a lock, and a slice with the node of each block
  of one chain. The index of a node is its height.

  Checked claims:
  * `word_part`, `word_shown`: an array of words has its elements.
  * `ViewAt.node`: the slice has the block of each height.
  * `Extends.view`: a view stays a view when more inputs come.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The object at `v` has the nodes of the chain with the headers `l`. The last
block has the node `t`. The first word of the object is the lock, which is no
part of this claim. -/
structure ViewAt (G : Program) (S : Given) (v t : Word) (l : List BlockHeader) : Prop where
  /-- The chain. -/
  chain : ChainAt G S t l
  /-- The slice can be read. -/
  shown : Shown G.p.readable 8 (v + 8#64, 24)
  /-- No function changes it. -/
  own : Within S.I (v + 8#64, 24)
  /-- It has one element for each block. -/
  size : readLE S.start (v + 16#64) 8 = BitVec.ofNat 64 l.length
  /-- The elements can be read. -/
  words : Shown G.p.readable 8 (readLE S.start (v + 8#64) 8, 8 * l.length)
  /-- No function changes them. -/
  inner : Within S.I (readLE S.start (v + 8#64) 8, 8 * l.length)
  /-- They are the nodes in the order of their heights. -/
  nodes : ∀ k < l.length, readLE S.start (readLE S.start (v + 8#64) 8 + BitVec.ofNat 64 (8 * k)) 8 =
    back S t (l.length - 1 - k)

variable {G : Program} {S S' : Given} {v t : Word} {l : List BlockHeader} {k n : Nat}

/-- An element of an array of words. -/
theorem word_part (a : Word) (lt : k < n) :
    Part (a + BitVec.ofNat 64 (8 * k), 8) (a, 8 * n) :=
  Part.at_ (s := (a, 8 * n)) _ _ (by rw [BitVec.toNat_ofNat]; dsimp only; omega)

/-- An element of an array of words can be read. -/
theorem word_shown {read : Word → Prop} {a : Word} (h : Shown read 8 (a, 8 * n)) (lt : k < n) :
    Shown read 8 (a + BitVec.ofNat 64 (8 * k), 8) := by
  refine ⟨?_, h.2.field _ _ (by dsimp only; omega)⟩
  have := h.1
  have := h.2.1
  dsimp only at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The element at a height is the block with this height. -/
theorem ViewAt.node (h : ViewAt G S v t l) (lt : k < l.length) :
    ChainAt G S (readLE S.start (readLE S.start (v + 8#64) 8 + BitVec.ofNat 64 (8 * k)) 8)
      (l.drop (l.length - 1 - k)) := by
  rw [h.nodes k lt]
  exact h.chain.drop (by omega)

/-- A chain is shorter than 2^31 blocks. -/
theorem ChainAt.low (h : ChainAt G S t l) : l.length < 2 ^ 31 := by
  cases l with
  | nil => decide
  | cons head rest => exact h.1.low

/-- A view is a view with more inputs. -/
theorem Extends.view (e : Extends S S') (h : ViewAt G S v t l) : ViewAt G S' v t l := by
  have at_ := e.read (h.own.part (r := (v + 8#64, 8)) (by region))
  refine ⟨e.chain h.chain, h.shown, e.within h.own,
    (e.read (h.own.part (by region))).trans h.size, ?_, ?_, fun k lt => ?_⟩
  · rw [at_]
    exact h.words
  · rw [at_]
    exact e.within h.inner
  · rw [at_, e.read (h.inner.part (word_part _ lt)), h.nodes k lt,
      e.back h.chain (by omega)]

end BtcLean.Impl.ISA.RV64.Go
