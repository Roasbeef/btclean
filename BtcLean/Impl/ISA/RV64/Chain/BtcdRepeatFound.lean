import BtcLean.Impl.ISA.RV64.Chain.BtcdRepeatWrite
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolBox
import BtcLean.Impl.ISA.RV64.Chain.Go.Verdict

/-!
  # The error of a repeated transaction in btcd on RV64

  Checked claims:
  * `leads_repeatFound`: `checkBIP0030` returns an error if a coin that it has found is not spent.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r u : Nat → Word} {m start : Memory} {a : Word}
  {hs ws new : List (Word × Nat)} {depth k cost : Nat} {e : CoinEntry}

set_option maxRecDepth 65536 in
/-- The entry of the coin is at `a`, and the outpoint is in the frame. -/
theorem leads_repeatFound {claim : (Nat → Word) → Memory → Prop} (rt : Runtime G)
    (types : BtcdTypes S) (code : ConnectCode G.p m)
    (now : Now G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551296#64) depth
      (repeatWrites (u 2)) (repeatHolds (u 2) (u 13) (u 10)) new k m)
    (pool : Pool G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551296#64)
      (repeatHolds (u 2) (u 13) (u 10)) hs m)
    (deep : G.deep ≤ depth) (cheap : 4 * G.fee ≤ k) (mem : (a, 40) ∈ hs)
    (entry : CoinEntryAt G S m a e)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551296#64, 320))
    (away : Separate (repeatWrites (u 2)) [(u 13, 8), (u 10 + 184#64, 8)])
    (link : (u 1).toNat % 2 = 0) (thread' : u 27 = G.thread)
    (top : r 2 = u 2 + 18446744073709551296#64) (thread : r 27 = G.thread) (at5 : r 5 = a)
    (back : readLE m (u 2 + 18446744073709551296#64) 8 = u 1)
    (finish : ∀ q last, q 10 = ruleErrorTable → (∀ s ∈ hs, Same s m last) →
      Now G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551296#64) depth
        (repeatWrites (u 2)) (repeatHolds (u 2) (u 13) (u 10)) new 0 last →
      Pool G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551296#64)
        (repeatHolds (u 2) (u 13) (u 10)) hs last → claim q last) :
    Leads G.p G.lib ⟨0x2f5f82#64, r, m⟩
      (Returned G ⟨btcdRV64ConnectNoRepeatsBase, u, start⟩ ws cost claim) := by
  obtain ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩ := code
  delta repeatWrites repeatHolds at *
  obtain ⟨clear, clear', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear'
  have type : Within S.I (0x51b560#64, 48) := types.ruleError.own
  have size : readLE S.start 0x51b560#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  have type' : Within S.I (0x4e33c0#64, 48) := types.hash.own
  have size' : readLE S.start 0x4e33c0#64 8 = 32#64 := types.hash.read 0 8 32 (by decide)
  have height := entry.height
  have cells := entry.cells.toShown
  have able := now.able
  have still := now.world.still
  have skirts := now.skirts
  have flag := rt.flag
  have was := pool
  have clear₁ := pool.away _ mem
  go_run
  go_keep pool rt.convTnoptr _ _ _ 32 1 with q heap ⟨made, object, copy⟩
  replace pool := pool.cons_stores was able (by region) made
  have first := bytes
  clear was able bytes
  have was := pool
  have able := now.able
  go_run
  go_keep pool rt.convT32 _ _ _ with q' heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  replace pool := pool.cons_unseen was able (by region) unseen₁
  replace first := same_all first bytes
  clear was able bytes
  have was := pool
  have able := now.able
  go_run
  go_keep pool rt.sprintf _ _ _ [(q 10, 32), (q' 10, 4)] 2 with q'' heap ⟨short, made', text⟩
  · change Shown G.p.readable 8 (_, 32)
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
  go_run
  go_keep pool rt.convT _ _ _ 24 8 with v heap ⟨fresh', error, copy'⟩
  go_run
  go_return
  exact finish _ _ (by simp only [↓readPut]) (same_all first bytes)
    (now.less (by region) (by region) (fun s mem => ⟨s, mem, .refl⟩) le_rfl (Nat.zero_le _))
    (pool.less (by region))

end BtcLean.Impl.ISA.RV64.Chain
