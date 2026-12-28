import BtcLean.Impl.ISA.RV64.Chain.Go.NewNode
import BtcLean.Impl.ISA.X86.Chain.BtcdBuildAncestor
import BtcLean.Impl.ISA.X86.Chain.Go.BigArithmetic
import BtcLean.Impl.ISA.X86.Chain.Go.Midway

/-!
  # The links of a new block node in btcd on x86-64

  After initBlockNode has copied the header into the node, it stores the
  pointer to the parent, the height and the total work. Then it calls
  buildAncestor.

  Checked claims:
  * `leads_linkNode`: the object is then the node of a block on top of the
    chain of the parent.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Big ChainAt Given NewNode NodeWords Now chainWork_lt skipHeight)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus.Pow
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {S : Given} {r q : Nat → Word} {m heap : Memory} {h : BlockHeader}
  {f g : Flags} {fs : Word}
  {l : List BlockHeader} {w d : Word} {len cap cost : Nat}

private theorem next_word {n : Nat} (low : n + 1 < 2 ^ 31) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64
      (BitVec.setWidth 32 (BitVec.ofNat 64 n) + 1#32) >>> 0)) = BitVec.ofNat 64 (n + 1) := by
  rw [BitVec.ushiftRight_zero, narrow_ofNat, ← BitVec.ofNat_add, narrow_wide,
    wide_small (by omega)]

set_option exponentiation.threshold 320 in
set_option maxRecDepth 65536 in
/-- The rest of initBlockNode for a node that has the fields of the header. -/
theorem leads_linkNode (rt : Runtime G) (math : BigArithmetic G)
    (code : Linked G.p BtcdHeaderAMD64.image heap)
    (ready : Ready G S r m [(r 4 + 8#64, 24), (r 0, 120)] [] (G.deep + 128 + 80 + 256) cost)
    (mid : Midway G 248 r m q heap)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 24), (r 0, 120)], cost, m⟩
      (r 4 + 18446744073709551360#64)
      (G.deep + 128 + 80)
      [(d, 8 * cap), (w, 32), (r 4 + 18446744073709551360#64, 256), (r 0, 120)]
      [(d, 8 * cap), (w, 32), (r 4 + 18446744073709551360#64, 256), (r 4 + 8#64, 24), (r 0, 120),
        (r 4, 8)]
      [(d, 8 * cap), (w, 32)] G.fee heap)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24))
    (obj : Owned (reads G.p) (writes G.p) 8 (r 0, 120))
    (sum : Owned (reads G.p) (writes G.p) 8 (w, 32))
    (slice : Owned (reads G.p) (writes G.p) 8 (d, 8 * cap))
    (apart : Apart (r 4 + 18446744073709551360#64, 256) (r 0, 120))
    (apart₁ : Apart (w, 32) (r 4 + 18446744073709551360#64, 256))
    (apart₂ : Apart (w, 32) (r 0, 120)) (apart₃ : Apart (w, 32) (d, 8 * cap))
    (apart₄ : Apart (d, 8 * cap) (r 4 + 18446744073709551360#64, 256))
    (apart₅ : Apart (d, 8 * cap) (r 0, 120))
    (apart₆ : Apart (w, 32) (r 4 + 8#64, 24)) (apart₇ : Apart (d, 8 * cap) (r 4 + 8#64, 24))
    (apart₈ : Apart (r 0, 120) (r 4 + 8#64, 24)) (at_ : q 3 = r 0)
    (slot : readLE heap (r 4 + 8#64) 8 = r 0) (slot₁ : readLE heap (r 4 + 24#64) 8 = r 1)
    (node : NodeWords heap (r 0) 0#64 0#64 w 0 h)
    (value : Big heap w d len cap (blockProof h.bits)) (few : cap ≤ 64)
    (parent : ChainAt G.base S (r 1) l) (low : l.length + 1 < 2 ^ 31) :
    Leads G.p G.lib ⟨0x7a53a5#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64InitNodeBase, r, f, m, fs⟩ [(r 4 + 8#64, 24), (r 0, 120)] cost
        fun _ heap => NewNode G.base S m heap (r 0) (r 1) l h) := by
  have flag := rt.flag
  xgo_resume 248
  xgo_run
  obtain _ | ⟨head, rest⟩ := l
  · rw [ite_eq_left (show r 1 = 0#64 from parent)]
    xgo_run
    xgo_return
    rw [show r 1 = 0#64 from parent]
    refine ⟨0#64, w, d, len, cap, node, .inl rfl, made _ (.tail _ (.head _)), made _ (.head _), sum,
      slice, ?_, few⟩
    simpa only [chainWork, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero] using value
  rw [ite_eq_right parent.1.some]
  have own₁ := parent.1.own
  have shown₁ : Shown (reads G.p) _ _ := parent.1.shown
  have height₁ := parent.1.height
  have low₁ := parent.1.low
  obtain ⟨d₂, len₂, cap₂, big₂⟩ := parent.2.2.2
  have own₂ := big₂.own
  have own₃ := big₂.inner
  have shown₂ : Shown (reads G.p) _ _ := big₂.shown
  have shown₃ : Shown (reads G.p) _ _ := big₂.words
  have few₂ := big₂.few
  have field := node.sum
  have empty := node.skip
  xgo_run
  xgo_meet 0x7a53cc [2, 3] with u heap
  replace node : NodeWords heap (r 0) 0#64 0#64 w 0 h := node.same (by region)
  replace value : Big heap w d len cap (blockProof h.bits) := value.same (by region) (by region)
  replace now := (now.input own₂).input own₃
  xgo_run
  xgo_call math.addSelf _ _ _ _ _ d₂ d len₂ cap₂ len cap (chainWork (head :: rest))
    (blockProof h.bits) with u heap
    ⟨eq, d₁, len₁, cap₁, few₁, fresh, own₄, big₁⟩
  · exact value.same (by region) (by region)
  · exact big₂.value.same
      (same_still (fun _ _ => rfl) (now.stores (by region)).world.still own₂)
      (same_still (fun _ _ => rfl) (now.stores (by region)).world.still own₃)
  replace node : NodeWords heap (r 0) (r 1) 0#64 w (rest.length + 1) h := by
    refine node.link ?_ ?_ ?_ ?_ (by region) (by region)
    all_goals simp only [readMemory]
    · exact next_word (by omega)
  xgo_run
  xgo_meet 0x7a5412 [0, 1 ↦ r 0] with u heap
  xgo_run
  xgo_call leads_buildAncestor rt code (l := head :: rest) with u heap skip
  · exact next_word (by omega)
  · simp
  replace node : NodeWords heap (r 0) (r 1)
      (RV64.Go.back S (r 1) (rest.length - skipHeight (rest.length + 1))) w
      (rest.length + 1) h := by
    refine node.link ?_ (skip.trans ?_) ?_ ?_ (by region) (by region)
    all_goals simp only [readMemory, List.length_cons, Nat.add_sub_cancel]
    exact next_word (by omega)
  replace big₁ : Big heap w d₁ len₁ cap₁ _ := big₁.same (by region) (by region)
  xgo_run
  xgo_return
  have few₃ : len ≤ 5 := value.limbs.few (by
    rw [Int.natAbs_natCast]
    exact (blockProof_lt h.bits).trans (Nat.pow_lt_pow_right (by decide) (by decide)))
  have few₄ : len₂ ≤ 5 := big₂.value.limbs.few (by
    rw [Int.natAbs_natCast]
    exact chainWork_lt (by rw [List.length_cons]; omega))
  refine ⟨_, w, d₁, len₁, cap₁, node, .inr ⟨by simp, by simp⟩,
    made _ (.tail _ (.tail _ (.head _))), made _ (.head _), sum, own₄, ?_, by omega⟩
  have total : ((chainWork (h :: head :: rest) : Nat) : Int) =
      chainWork (head :: rest) + blockProof h.bits := by
    simp only [chainWork, List.map_cons, List.sum_cons]
    push_cast
    ring
  rw [total]
  exact big₁

end BtcLean.Impl.ISA.X86.Chain
