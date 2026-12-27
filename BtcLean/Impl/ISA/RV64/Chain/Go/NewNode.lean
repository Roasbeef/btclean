import BtcLean.Impl.ISA.RV64.Chain.Go.Keep
import BtcLean.Impl.ISA.RV64.Chain.Go.NodeWords

/-!
  # A new block at the end of a chain

  Checked claims:
  * `Limbs.few`: a number below 2^(64 k) has at most `k` words.
  * `chainWork_lt`: the total work of a chain has less than 320 bits.
  * `NewNode.chain`: a new node and its parent give a chain with one more
    block, once no function changes the new objects any more.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus.Pow

/-- The function has filled in the object at `a` as the node of a block on top
of the chain at `p`. It has made a new integer for the total work. -/
def NewNode (G : Program) (S : Given) (m heap : Memory) (a p : Word) (l : List BlockHeader)
    (h : BlockHeader) : Prop :=
  ∃ s w d len cap, NodeWords heap a p s w l.length h ∧
    (s = 0#64 ∨ l ≠ [] ∧ s = back S p (l.length - 1 - skipHeight l.length)) ∧
    Fresh G m heap [] (w, 32) ∧ Fresh G m heap [] (d, 8 * cap) ∧
    Owned G.p.readable G.p.writable 8 (w, 32) ∧
    Owned G.p.readable G.p.writable 8 (d, 8 * cap) ∧
    Big heap w d len cap (chainWork (h :: l)) ∧ cap ≤ 64

variable {G : Program} {S : Given} {m heap : Memory} {a p d : Word} {l : List BlockHeader}
  {h : BlockHeader} {len cap k v : Nat}

/-- A small number has few words. -/
theorem Limbs.few (limbs : Limbs m d len cap v) (lt : v < 2 ^ (64 * k)) : len ≤ k := by
  by_contra! more
  have := limbs.high (by omega)
  exact absurd (this.trans_lt lt) (not_lt.mpr (Nat.pow_le_pow_right (by decide) (by omega)))

/-- The total work of a chain with fewer than 2^31 blocks. -/
theorem chainWork_lt (low : l.length < 2 ^ 31) : chainWork l < 2 ^ (64 * 5) := by
  have le : chainWork l ≤ l.length * 2 ^ 256 := by
    clear low
    induction l with
    | nil => simp [chainWork]
    | cons head rest ih =>
      have := blockProof_lt head.bits
      simp only [chainWork, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      omega
  refine le.trans_lt ?_
  rw [show 2 ^ (64 * 5) = 2 ^ 64 * 2 ^ 256 by rw [← Nat.pow_add]]
  exact Nat.mul_lt_mul_of_pos_right (low.trans (by decide)) (by positivity)

/-- The new node is the last block of a longer chain. -/
theorem NewNode.chain (new : NewNode G S m heap a p l h) (still : Still S.I S.start heap)
    (parent : ChainAt G S p l) (some : a ≠ 0#64) (shown : Shown G.p.readable 8 (a, 120))
    (low : l.length + 1 < 2 ^ 31) :
    ∃ w d cap, Fresh G m heap [] (w, 32) ∧ Fresh G m heap [] (d, 8 * cap) ∧
      ChainAt G (S.keep heap [(a, 112), (w, 32), (d, 8 * cap)]) a (h :: l) := by
  obtain ⟨s, w, d, len, cap, node, skip, fresh, fresh', sum, slice, value, few⟩ := new
  refine ⟨w, d, cap, fresh, fresh', ?_⟩
  have more := extends_keep (rs := [(a, 112), (w, 32), (d, 8 * cap)]) still
  have own : Within (S.keep heap [(a, 112), (w, 32), (d, 8 * cap)]).I (a, 112) :=
    keep_within (.head _)
  have up := more.chain parent
  rw [← node.parent] at up
  refine ⟨⟨some, shown, own, ⟨?_, ?_, node.hash⟩, node.height, low, node.version, node.bits,
    node.nonce, node.time, ⟨?_, ?_, node.root⟩⟩, up, ?_, d, len, cap, ?_⟩
  · rw [h.hash.2]
    region
  · rw [h.hash.2]
    exact own.part (by region)
  · rw [h.merkleRoot.2]
    region
  · rw [h.merkleRoot.2]
    exact own.part (by region)
  · refine skip.imp node.skip.trans fun ⟨long, eq⟩ => node.skip.trans (eq.trans ?_)
    have pos := List.length_pos_iff.mpr long
    have below := skipHeight_lt pos
    rw [show l.length - skipHeight l.length = l.length - 1 - skipHeight l.length + 1 by omega, back]
    change _ = back _ (readLE heap a 8) _
    rw [node.parent, more.back parent (by omega)]
  · change BigAt _ _ (readLE heap (a + 48#64) 8) _ _ _ _
    rw [node.sum]
    exact ⟨sum.toShown, slice.toShown, keep_within (.tail _ (.head _)),
      keep_within (.tail _ (.tail _ (.head _))), value, few⟩

end BtcLean.Impl.ISA.RV64.Go
