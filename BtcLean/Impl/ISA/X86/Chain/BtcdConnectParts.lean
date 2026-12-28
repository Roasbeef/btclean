import BtcLean.Impl.ISA.X86.Chain.BtcdCoinSpend

/-!
  # The last part of btcd's connectTransaction on x86-64

  Checked claims:
  * `leads_connectPut`: the function adds the outputs and returns no error.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (BlockCoins CoinMapView Fresh Given Held SpentAt)
open BtcLean.Impl.ISA.RV64.Chain (connectTxWrites)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {r u : Nat → Word} {m start : Memory}
  {n height : Nat} {p : Word} {hs zs ws new : List (Word × Nat)}
  {depth k cost i e D : Nat} {bs : List Word} {txs : List Tx} {tx : Tx}
  {t : CoinTable} {l : List Coin} {g g₀ : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The function adds the outputs of the transaction and returns no error. The code does this at
two places. -/
theorem leads_connectPut {at_ : Word} {claim : (Nat → Word) → Memory → Prop}
    (lib : CoinRuntime G V) (gl : CoinInputs G S) (here : at_ = 0x7c7142#64 ∨ at_ = 0x7c736f#64)
    (state : SpendState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 0) depth new k p bs txs hs zs (u 7)
      n t l e m)
    (ready : Ready G S u start [(u 4 + 8#64, 32)] [(u 0, 8)] (G.deep + D) cost) (big : 184 ≤ D)
    (mid : Midway G 176 u start r m) (far : ∀ s ∈ hs, Away s zs)
    (one : bs[i]? = some (u 3)) (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (few : tx.body.outputs.val.length < 2 ^ 31)
    (short : ∀ o ∈ tx.body.outputs.val, o.scriptPubKey.code.val.length < 2 ^ 31)
    (low : height < 2 ^ 31) (deep : G.deep + 632 ≤ depth)
    (cheap : idCost G tx + addCost G V tx.body.outputs.val.length n ≤ k)
    (view : Shown (reads G.p) 8 (u 0, 8)) (at0 : r 0 = u 0) (at3 : r 3 = u 3)
    (at1 : r 1 = BitVec.ofNat 64 height) (map : readLE m (u 0) 8 = p)
    (finish : ∀ q last hs', q 0 = 0#64 → q 3 = 0#64 →
      BlockCoins G.base S V last p bs txs hs'
        (t.putAll ⟨height, decide tx.Coinbase⟩ tx.body.creates)
        (n + tx.body.outputs.val.length) → SpentAt G.base S last (u 7) zs l e →
      (∀ s ∈ hs', Fresh G.base start last hs s) → (∀ s ∈ hs', Away s zs) →
      (∀ s ∈ zs, Held G.base (u 4 + 18446744073709551432#64) last s) → claim q last) :
    Leads G.p G.lib ⟨at_, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64CoinConnectBase, u, g₀, start, fs⟩ ws cost claim) := by
  obtain ⟨code, now, pool, coins, spent⟩ := state
  have code' := code.coins
  delta connectTxWrites connectTxHolds at *
  xgo_resume 176
  rcases here with rfl | rfl
  all_goals
    xgo_run
    refine leads_callAddAll lib gl now pool.split.1 pool.split.2 far code coins one two small few
      short low ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ deep ?_ ?_ ?_ ?_ ?_ cheap ?_ view ?root ?_
      ?onward
    case root => simp only [readMemory]
    case onward =>
      clear pool coins
      xgo_next q heap ⟨other, bytes, hs', coins, pool, far', fresh⟩
      xgo_run
      xgo_return
      exact finish _ _ hs' (by simp only [↓readPut]) (by simp only [↓readPut]) coins
        (spent.same bytes) fresh far' other.held
    all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
