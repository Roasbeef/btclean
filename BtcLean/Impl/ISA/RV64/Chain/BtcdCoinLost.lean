import BtcLean.Impl.ISA.RV64.Chain.BtcdSpentCopy

/-!
  # The error of a lost coin in btcd on RV64

  Checked claims:
  * `leads_coinLost`: `connectTransaction` returns an error if the view has no entry for an input.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r u : Nat → Word} {m start : Memory} {o v : Word}
  {hs ws new : List (Word × Nat)} {depth k cost : Nat}

set_option maxRecDepth 65536 in
/-- The outpoint of the input is at `o`. -/
theorem leads_coinLost {claim : (Nat → Word) → Memory → Prop} (rt : Runtime G)
    (errors : ErrorLibrary G)
    (type : Constant S btcdRV64OutPointTypeBase btcdRV64OutPointType)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdCoinsRV64.image m)
    (sanity : Linked G.p BtcdSanityRV64.image m)
    (now : Now G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551432#64) depth
      (connectTxWrites (u 2)) (connectTxHolds (u 2) v) new k m)
    (pool : Pool G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551432#64)
      (connectTxHolds (u 2) v) hs m)
    (deep : G.deep ≤ depth) (cheap : 3 * G.fee ≤ k)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551432#64, 184))
    (_ : Away (u 2 + 18446744073709551432#64, 184) [(u 2 + 8#64, 32), (v, 8)])
    (shown : Shown G.p.readable 8 (o, 36)) (own : Within S.I (o, 36))
    (link : (u 1).toNat % 2 = 0) (thread' : u 27 = G.thread)
    (top : r 2 = u 2 + 18446744073709551432#64) (thread : r 27 = G.thread)
    (back : readLE m (u 2 + 18446744073709551432#64) 8 = u 1)
    (saved : readLE m (u 2 + 18446744073709551528#64) 8 = o)
    (finish : ∀ q last, q 10 ≠ 0#64 → (∀ s ∈ hs, Same s m last) →
      Pool G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551432#64)
        (connectTxHolds (u 2) v) hs last → claim q last) :
    Leads G.p G.lib ⟨0x2f7f04#64, r, m⟩
      (Returned G ⟨btcdRV64CoinConnectBase, u, start⟩ ws cost claim) := by
  delta connectTxWrites connectTxHolds at *
  have type_ : Within S.I (0x52c880#64, 48) := type.own
  have size : readLE S.start 0x52c880#64 8 = 36#64 := type.read 0 8 36 (by decide)
  replace now := now.input own
  replace pool := pool.input own
  have able := now.able
  have still := now.world.still
  have skirts := now.skirts
  have flag := rt.flag
  have was := pool
  go_run
  go_keep pool rt.convTnoptr _ _ _ 36 4 with q heap ⟨made, object, copy⟩
  replace pool := pool.cons_stores was able (by region) made
  have first := bytes
  clear was able bytes
  have was := pool
  have able := now.able
  go_run
  go_keep pool errors.sprintf _ _ _ [(q 10, 36)] 1 with q' heap ⟨short, made', text⟩
  · change Shown G.p.readable 8 (_, 16)
    region
  · intro i lt
    obtain rfl : i = 0 := by omega
    simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero]
    exact .outPoint (by region) (by region)
  replace pool := pool.cons_stores was able (by region) made'
  replace first := same_all first bytes
  clear was able bytes
  go_run
  go_keep pool errors.convString _ _ _ with q'' heap ⟨some, held, unseen, shown', len, data⟩
  go_run
  go_return
  exact finish _ _ (by simp only [↓readPut]; decide) (same_all first bytes)
    (pool.less (by region))

end BtcLean.Impl.ISA.RV64.Chain
