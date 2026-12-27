import BtcLean.Impl.ISA.BlockImages.BtcdWorkAMD64
import BtcLean.Impl.ISA.RV64.Chain.CompactWork
import BtcLean.Impl.ISA.X86.Chain.BtcdCompactToBig
import BtcLean.Impl.ISA.X86.Chain.BtcdGlobals
import BtcLean.Impl.ISA.X86.Chain.BtcdTypes
import BtcLean.Impl.ISA.X86.Chain.Go.BigArithmetic
import BtcLean.Impl.ISA.X86.Chain.Go.BigZero
import BtcLean.Impl.ISA.X86.Chain.Go.Leaf
import BtcLean.Impl.ISA.X86.Chain.Go.Tactic

/-!
  # CalcWork in btcd on x86-64

  The function decodes a target. A target that is not positive has no work.
  For all others it divides `2 ^ 256` by the target plus one.

  Checked claims:
  * `leads_calcWork`: the function returns the integer `blockProof` for every
    encoding, also for negative targets and for those that overflow.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Big Limbs Given count_ne_zero)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus.Pow
open BtcLean.Impl.ISA.RV64.Chain
open Go Wide

variable {G : Program} {S : Given} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- CalcWork returns the work of an encoding. -/
theorem leads_calcWork (rt : Runtime G) (big : BigLibrary G) (math : BigArithmetic G)
    (code : Linked G.p BtcdWorkAMD64.image m)
    (types : BtcdTypes S) (globals : BtcdGlobals G S)
    (ready : Ready G S r m [(r 4 + 8#64, 8)] [] (G.deep + 128 + 80) (8 * G.fee)) :
    Leads G.p G.lib ⟨btcdAMD64CalcWorkBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64CalcWorkBase, r, f, m, fs⟩ [(r 4 + 8#64, 8)] (8 * G.fee) fun q heap =>
        NewBig G m heap (q 0) (blockProof (bitsOf (r 0)))) := by
  have flag := rt.flag
  have own : Within S.I (0xa32580#64, 48) := types.bigInt.own
  have size : readLE S.start 0xa32580#64 8 = 32#64 := types.bigInt.read 0 8 32 (by decide)
  obtain ⟨a1, d1, l1, c1, one⟩ := globals.one
  obtain ⟨a2, d2, l2, c2, most⟩ := globals.most
  xgo_start 72
  xgo_run
  xgo_call leads_compactToBig rt big code types.bigInt types.word with q heap
    ⟨d, len, cap, fresh, fresh', obj, slice, apart, value, few⟩
  have size' := value.size
  have sign' := value.sign
  have small : len < 2 ^ 32 := lt_of_le_of_lt value.limbs.fit value.limbs.small
  by_cases low : compactBig (bitsOf (r 0)) ≤ 0
  · rw [work_none (not_lt.mpr low)]
    xgo_run
    refine leads_branch (fun none => ?_) fun some => ?_
    · xgo_run
      xgo_call rt.newObject _ _ _ _ _ 32 8 with q heap ⟨fresh, obj, zeros⟩
      xgo_run
      xgo_return
      exact .zero (made _ (.head _)) obj zeros
    · have minus : compactBig (bitsOf (r 0)) < 0 :=
        lt_of_le_of_ne low fun zero => some (by rw [value.zero_iff.mpr zero])
      rw [ite_eq_left minus] at sign'
      xgo_run
      xgo_call rt.newObject _ _ _ _ _ 32 8 with q heap ⟨fresh, obj, zeros⟩
      xgo_run
      xgo_return
      exact .zero (made _ (.head _)) obj zeros
  · rw [work_some (not_le.mp low)]
    have some : ¬BitVec.ofNat 64 len = 0#64 := count_ne_zero (by omega)
      (Nat.pos_of_ne_zero fun zero => low (le_of_eq (value.zero_iff.mp zero)))
    rw [ite_eq_right (by omega)] at sign'
    generalize compactBig (bitsOf (r 0)) = t at *
    have shown₁ : Shown (reads G.p) 8 (a1, 32) := one.big.shown
    have words₁ : Shown (reads G.p) 8 (d1, 8 * c1) := one.big.words
    have value₁ := one.big.value
    have ptr₁ := one.ptr
    have var₁ : Shown (reads G.p) 8 (0xfb1118#64, 8) := one.shown
    have own₁ := one.own
    have inner₁ := one.big.own
    have deep₁ := one.big.inner
    have shown₂ : Shown (reads G.p) 8 (a2, 32) := most.big.shown
    have words₂ : Shown (reads G.p) 8 (d2, 8 * c2) := most.big.words
    have value₂ := most.big.value
    have ptr₂ := most.ptr
    have var₂ : Shown (reads G.p) 8 (0xfb1120#64, 8) := most.shown
    have own₂ := most.own
    have inner₂ := most.big.own
    have deep₂ := most.big.inner
    replace now := (((now.input inner₁).input deep₁).input inner₂).input deep₂
    have still := now.world.still
    replace value₁ : Big heap a1 d1 l1 c1 1 := value₁.same
      (same_still (fun _ _ => rfl) still inner₁) (same_still (fun _ _ => rfl) still deep₁)
    have few₁ := one.big.few
    xgo_run
    rw [ite_eq_right some]
    xgo_run
    xgo_call math.add _ _ _ _ _ d d1 len cap l1 c1 t 1 with q heap
      ⟨at', d3, l3, c3, room, fresh₃, slice₃, value₃⟩
    · constructor
      all_goals try simp only [readMemory]
      · rfl
      · rfl
      · rw [Int.natAbs_zero]
        exact Limbs.nil _ _
    · exact value.same (by region) (by region)
    · exact value₁.same (by region) (by region)
    have low₁ : l1 ≤ 64 := value₁.limbs.fit.trans few₁
    have low₂ : len ≤ 64 := value.limbs.fit.trans few
    xgo_run
    xgo_call rt.newObject _ _ _ _ _ 32 8 with q heap ⟨fresh, obj, zeros⟩
    replace value₂ : Big heap a2 d2 l2 c2 (2 ^ 256) := value₂.same
      (same_still (fun _ _ => rfl) now.world.still inner₂)
      (same_still (fun _ _ => rfl) now.world.still deep₂)
    xgo_run
    xgo_call math.div _ _ _ _ _ d2 d3 l2 c2 l3 c3 (2 ^ 256) (t + 1) with q heap
      ⟨at₄, d4, l4, c4, room', fresh₄, slice₄, value₄⟩
    · exact (Big.of_zeros zeros).same (by region) fun _ hit => absurd hit (Nat.not_lt_zero _)
    · exact value₂.same (by region) (by region)
    · have := most.big.few
      omega
    · exact value₃.same (by region) (by region)
    xgo_run
    xgo_return
    have short : l2 ≤ 5 := by
      by_contra long
      have := value₂.limbs.high (by omega)
      exact absurd ((Nat.pow_le_pow_iff_right (by decide)).mp this) (by omega)
    exact ⟨d4, l4, c4, made _ (.tail _ (.head _)), made _ (.head _), by assumption, slice₄,
      by region, value₄, by omega⟩

end BtcLean.Impl.ISA.X86.Chain
