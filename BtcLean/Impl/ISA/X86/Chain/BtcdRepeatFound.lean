import BtcLean.Impl.ISA.X86.Chain.BtcdRepeatEach
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolBox
import BtcLean.Impl.ISA.X86.Chain.Go.Verdict

/-!
  # The error of a repeated transaction in btcd on x86-64

  Checked claims:
  * `leads_repeatFound`: `checkBIP0030` returns an error if a coin that it has found is not spent.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinEntryAt Given Now Pool same_all)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r u : Nat → Word} {m start : Memory} {a : Word}
  {hs ws new : List (Word × Nat)} {depth k cost D : Nat} {e : CoinEntry}
  {g g₀ : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The entry of the coin is at `a`, and the outpoint is in the frame. -/
theorem leads_repeatFound {claim : (Nat → Word) → Memory → Prop} (rt : Runtime G)
    (types : BtcdTypes S) (code : ConnectCode G m)
    (now : Now G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551288#64) depth
      (repeatWrites (u 4)) (repeatHolds (u 4) (u 7) (u 0)) new k m)
    (pool : Pool G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551288#64)
      (repeatHolds (u 4) (u 7) (u 0)) hs m)
    (deep : G.deep ≤ depth) (cheap : 4 * G.fee ≤ k) (mem : (a, 40) ∈ hs)
    (entry : CoinEntryAt G.base S m a e)
    (ready : Ready G S u start [(u 4 + 8#64, 32)] [(u 7, 8), (u 0 + 184#64, 8)] D cost)
    (big : 328 ≤ D) (mid : Midway G 320 u start r m) (at2 : r 2 = a)
    (finish : ∀ q last, q 0 = ruleErrorTable → (∀ s ∈ hs, Same s m last) →
      Now G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551288#64) depth
        (repeatWrites (u 4)) (repeatHolds (u 4) (u 7) (u 0)) new 0 last →
      Pool G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551288#64)
        (repeatHolds (u 4) (u 7) (u 0)) hs last → claim q last) :
    Leads G.p G.lib ⟨0x7cbe37#64, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64ConnectNoRepeatsBase, u, g₀, start, fs⟩ ws cost claim) := by
  obtain ⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩ := code
  delta repeatWrites repeatHolds at *
  have type : Within S.I (0xa4fc60#64, 48) := types.ruleError.own
  have size : readLE S.start 0xa4fc60#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  have type' : Within S.I (0xa17480#64, 48) := types.hash.own
  have size' : readLE S.start 0xa17480#64 8 = 32#64 := types.hash.read 0 8 32 (by decide)
  have height := entry.height
  have cells : Shown (reads G.p) 8 (a, 40) := entry.cells.toShown
  xgo_resume 320
  have flag := rt.flag
  have was := pool
  have able := now.able
  have clear₁ := pool.away _ mem
  xgo_run
  xgo_keep pool rt.convTnoptr _ _ _ _ _ 32 1 with q₁ heap ⟨made, object, copy⟩
  replace pool := pool.cons_stores was able (by region) made
  have first := bytes
  clear was able bytes
  have was := pool
  have able := now.able
  xgo_run
  xgo_keep pool rt.convT32 _ _ _ _ _ with q₂ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  replace pool := pool.cons_unseen was able (by region) unseen₁
  replace first := same_all first bytes
  clear was able bytes
  have was := pool
  have able := now.able
  xgo_run
  xgo_keep pool rt.sprintf _ _ _ _ _ [(q₁ 0, 32), (q₂ 0, 4)] 2 with q₃ heap ⟨short, made', text⟩
  · change Shown (reads G.p) 8 (_, 32)
    region
  · intro i lt
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero,
      Nat.mul_one, Nat.reduceAdd]
    · exact .hash object.toShown (by region)
    · exact .number _ 4 (by decide) (by region) (by region)
  replace pool := pool.cons_stores was able (by region) made'
  replace first := same_all first bytes
  clear was able bytes
  xgo_run
  xgo_keep pool rt.convT _ _ _ _ _ 24 8 with v last ⟨fresh', error, copy'⟩
  xgo_run
  xgo_return
  exact finish _ _ (by simp only [↓readPut]) (same_all first bytes)
    (now.less (by region) (by region) (fun s mem => ⟨s, mem, .refl⟩) le_rfl (Nat.zero_le _))
    (pool.less (by region))

end BtcLean.Impl.ISA.X86.Chain
