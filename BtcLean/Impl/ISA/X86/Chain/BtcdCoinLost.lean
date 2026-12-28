import BtcLean.Impl.ISA.X86.Chain.BtcdSpentCopy

/-!
  # The error of a lost coin in btcd on x86-64

  Checked claims:
  * `leads_coinLost`: `connectTransaction` returns an error if the view has no entry for an input.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Constant Given Now Pool same_all)
open BtcLean.Impl.ISA.RV64.Chain (connectTxWrites)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r u : Nat → Word} {m start : Memory} {o : Word}
  {hs ws new : List (Word × Nat)} {depth k cost D : Nat} {g g₀ : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The outpoint of the input is at `o`. -/
theorem leads_coinLost {claim : (Nat → Word) → Memory → Prop} (rt : Runtime G)
    (errors : ErrorLibrary G)
    (type : Constant S btcdAMD64OutPointTypeBase btcdAMD64OutPointType)
    (code : Linked G.p BtcdCoinsAMD64.image m)
    (ready : Ready G S u start [(u 4 + 8#64, 32)] [(u 0, 8)] (G.deep + D) cost) (big : 184 ≤ D)
    (mid : Midway G 176 u start r m)
    (now : Now G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551432#64) depth
      (connectTxWrites (u 4)) (connectTxHolds (u 4) (u 0)) new k m)
    (pool : Pool G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551432#64)
      (connectTxHolds (u 4) (u 0)) hs m)
    (deep : G.deep ≤ depth) (cheap : 3 * G.fee ≤ k)
    (shown : Shown (reads G.p) 8 (o, 36)) (own : Within S.I (o, 36))
    (place : readLE m (u 4 + 18446744073709551520#64) 8 = o)
    (finish : ∀ q last, q 0 ≠ 0#64 → (∀ s ∈ hs, Same s m last) →
      Pool G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551432#64)
        (connectTxHolds (u 4) (u 0)) hs last → claim q last) :
    Leads G.p G.lib ⟨0x7c7305#64, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64CoinConnectBase, u, g₀, start, fs⟩ ws cost claim) := by
  delta connectTxWrites connectTxHolds at *
  have type_ : Within S.I (0xa4fee0#64, 48) := type.own
  have size : readLE S.start 0xa4fee0#64 8 = 36#64 := type.read 0 8 36 (by decide)
  replace now := now.input own
  replace pool := pool.input own
  have able := now.able
  xgo_resume 176
  have was := pool
  xgo_run
  xgo_keep pool rt.convTnoptr _ _ _ _ _ 36 4 with q heap ⟨made, object, copy⟩
  replace pool := pool.cons_stores was able (by region) made
  have first := bytes
  clear was able bytes
  have was := pool
  have able := now.able
  xgo_run
  xgo_keep pool errors.sprintf _ _ _ _ _ [(q 0, 36)] 1 with q' heap ⟨short, made', text⟩
  · change Shown (reads G.p) 8 (_, 16)
    region
  · intro i lt
    obtain rfl : i = 0 := by omega
    simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero]
    exact .outPoint (by region) (by region)
  replace pool := pool.cons_stores was able (by region) made'
  replace first := same_all first bytes
  clear was able bytes
  xgo_run
  xgo_keep pool errors.convString _ _ _ _ _ with q'' heap ⟨some, held, unseen, shown', len, data⟩
  xgo_run
  xgo_return
  exact finish _ _ (by simp only [↓readPut]; decide) (same_all first bytes)
    (pool.less (by region))

end BtcLean.Impl.ISA.X86.Chain
