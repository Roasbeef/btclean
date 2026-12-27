import BtcLean.Impl.ISA.RV64.Chain.Connect.RunState

/-!
# The state between two rounds of the loop in `ConnectBlock`

Checked claims: none, this module has a definition only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus (ConnectContext maxBlockSigOpsCost maxMoney)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)}

/-- The loop has checked the first `i` transactions of `count`. It has used the room `total` except
for `left`. The coins in the undo data are `made`. -/
structure RoundState (V : CoinView p H) (lib : Library) (cell : Word) (r : Nat → Word)
    (C : ConnectContext) (K : ScriptCaches p H) (F : List (Word × Nat)) (m : Memory)
    (total count i cost fees : Nat) (coins : UtxoSet) (left : Nat) (made : List (List Coin))
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The cost of the signature operations is within the limit. -/
  few : cost ≤ maxBlockSigOpsCost
  /-- The fees are in range. -/
  under : fees ≤ maxMoney
  /-- The registers and the memory. -/
  holds : ∃ a used F' o len,
    RunState V lib cell r C K F m a i cost fees coins used F' o len u heap ∧
      used + left ≤ total ∧ o.count = count ∧ o.spent.length = i ∧
        o.rows.map (fun row => row.2.map Prod.fst) = made

end BtcLean.Impl.ISA.RV64.Chain
