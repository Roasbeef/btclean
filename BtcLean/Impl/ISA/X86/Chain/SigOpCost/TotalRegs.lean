import BtcLean.Impl.ISA.X86.Chain.Coins.Viewing
import BtcLean.Impl.ISA.X86.Chain.Reached
import BtcLean.Impl.ISA.X86.Chain.SigOpCost.TotalSite

/-!
# The registers and the end of `GetTransactionSigOpCost` on x86-64

Checked claims:

* `totalEnd`: the end of the function gives the cost to the caller.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Spread Through)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H} {fs : Word}
  {r u : Nat → Word} {f g : Flags} {tx : Tx} {utxos : UtxoSet} {coins : List Coin}
  {F F' : List (Word × Nat)} {n spent cost : Nat} {m heap : Memory}

/-- What the function returns: the cost `n`. -/
def TotalBack (V : CoinView p H) (r : Nat → Word) (f : Flags) (fs : Word) (utxos : UtxoSet)
    (F : List (Word × Nat)) (cost n : Nat) (m : Memory) : State → Prop :=
  Handed H ⟨coreAMD64GetTransactionSigOpCostBase, r, f, m, fs⟩ (F ++ [(r 4 - 65736#64, 65736)])
    fun q heap => q 0 = BitVec.ofNat 64 n ∧
      Through H (V.room (r 6)) F [(r 4 - 65736#64, 65736)] cost m heap ∧
        ∃ F', Spread H m F F' ∧ V.holds (r 6) utxos F' heap

/-- The registers of the function. The cost so far is `n`. -/
structure TotalRegs (n : Nat) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 88#64
  /-- The cost. -/
  u12 : u 12 = BitVec.ofNat 64 n
  /-- The flags. -/
  u13 : u 13 = ((r 2).setWidth 32).setWidth 64
  /-- The transaction. -/
  u14 : u 14 = r 7
  /-- The direction flag. -/
  df : Forward u

set_option maxRecDepth 65536 in
/-- The end of the function. -/
theorem totalEnd (host : Host p lib fs) (site : CostSite V r 65736 tx utxos coins F m)
    (now : Viewing V fs r 65736 (r 6) utxos F m spent F' heap) (few : spent ≤ cost)
    (u4 : u 4 = r 4 - 88#64) (df : Forward u) (u12 : u 12 = BitVec.ofNat 64 n) :
    Leads p lib ⟨coreAMD64GetTransactionSigOpCostBase + 203#64, u, g, heap, fs⟩
      (TotalBack V r f fs utxos F cost n m) := by
  have link := site.link
  have stack := site.stack
  have top := site.top
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨code, callees, back, s15, s14, s13, s12, s5, s3, sg⟩ := id now.saved
  have code' := code .getTransactionSigOpCost
  replace now := fun _ : Unit => now
  x_run code'
  x_run code'
  exact handed_back (by x_fact) (by x_fact) (by x_fact) (by x_fact) (now ()).step.keeps
    ⟨by x_fact, (now ()).step.less (fun _ => V.room_less) few, F', (now ()).grown, (now ()).view⟩

/-- The function is at the offset `o`, the inputs start at `b` and the cost so far is `n`. -/
def TotalAt (V : CoinView p H) (fs : Word) (r : Nat → Word) (b : Word) (tx : Tx)
    (utxos : UtxoSet) (F : List (Word × Nat)) (m : Memory) (o : Word) (n spent : Nat) :
    State → Prop :=
  Reached (coreAMD64GetTransactionSigOpCostBase + o) fs fun u heap => TotalRegs n r u ∧
    u 2 = b ∧ u 6 = b + BitVec.ofNat 64 (104 * tx.body.inputs.val.length) ∧
      readLE heap (r 4 - 80#64) 8 = r 6 ∧
        ∃ F', Viewing V fs r 65736 (r 6) utxos F m spent F' heap

end BtcLean.Impl.ISA.X86.Chain
