import BtcLean.Impl.ISA.BlockImages.BtcdCacheAMD64
import BtcLean.Impl.ISA.RV64.Chain.BtcdCacheLost
import BtcLean.Impl.ISA.X86.Chain.BtcdCoinLost

/-!
  # A missing input in btcd's coin cache on x86-64

  Checked claims:
  * `leads_cacheLost`: `(*utxoCache).addTxIn` returns an error for a coin that it does not find.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Constant Given Now Pool same_all)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r u : Nat → Word} {m start : Memory} {v o : Word}
  {es hs ws new : List (Word × Nat)} {depth k cost R : Nat} {g g₀ : Flags} {fs : Word}

/-- The ranges that `addTxIn` writes on its own, apart from the coins and the spent coins: the
frame with the return address of a call, the arguments and the count of the memory. The caller
has the stack pointer `x`, and the cache is at `v`. -/
abbrev cacheSpendWrites (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551392#64, 224), (x + 8#64, 24), (v + 88#64, 8)]

/-- The ranges that it holds: also the return address. -/
abbrev cacheSpendHolds (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551392#64, 224), (x + 8#64, 24), (v + 88#64, 8), (x, 8)]

set_option maxRecDepth 65536 in
/-- The outpoint of the input is at `o`. -/
theorem leads_cacheLost {claim : (Nat → Word) → Memory → Prop} (rt : Runtime G)
    (errors : ErrorLibrary G)
    (type : Constant S btcdAMD64OutPointTypeBase btcdAMD64OutPointType)
    (code : Linked G.p BtcdCacheAMD64.image m)
    (ready : Ready G S u start [(u 4 + 8#64, 24), (v + 88#64, 8)] es R cost)
    (big : 224 ≤ R) (mid : Midway G 216 u start r m)
    (now : Now G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551392#64) depth
      (cacheSpendWrites (u 4) v) (cacheSpendHolds (u 4) v) new k m)
    (pool : Pool G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551392#64)
      (cacheSpendHolds (u 4) v) hs m)
    (deep : G.deep ≤ depth) (cheap : 3 * G.fee ≤ k)
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 24))
    (shown : Shown (reads G.p) 8 (o, 36)) (own : Within S.I (o, 36))
    (saved : readLE m (u 4 + 16#64) 8 = o)
    (finish : ∀ q last, q 0 ≠ 0#64 → Still S.I S.start last → (∀ s ∈ hs, Same s m last) →
      Pool G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551392#64)
        (cacheSpendHolds (u 4) v) hs last → claim q last) :
    Leads G.p G.lib ⟨0x7c4886#64, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64CacheSpendBase, u, g₀, start, fs⟩ ws cost claim) := by
  delta cacheSpendWrites cacheSpendHolds at *
  have type_ : Within S.I (0xa4fee0#64, 48) := type.own
  have size : readLE S.start 0xa4fee0#64 8 = 36#64 := type.read 0 8 36 (by decide)
  replace now := now.input own
  replace pool := pool.input own
  have able := now.able
  have still := now.world.still
  xgo_resume 216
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
  exact finish _ _ (by simp only [↓readPut]; decide) now.world.still (same_all first bytes)
    (pool.less (by region))

end BtcLean.Impl.ISA.X86.Chain
