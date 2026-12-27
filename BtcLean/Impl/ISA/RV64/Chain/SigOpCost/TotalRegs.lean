import BtcLean.Impl.ISA.RV64.Chain.SigOpCost.TotalSite

/-!
# The registers and the end of `GetTransactionSigOpCost`

Checked claims:

* `totalEnd`: the end of the function gives the cost to the caller.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count (sx)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell b : Word} {tx : Tx} {utxos : UtxoSet} {coins : List Coin}
  {F F' : List (Word × Nat)} {i n spent cost : Nat} {m heap : Memory} {flags : Flags}

/-- What the function returns: the cost `n`. -/
def TotalBack (V : CoinView p H) (r : Nat → Word) (utxos : UtxoSet) (F : List (Word × Nat))
    (cost n : Nat) (m : Memory) : State → Prop :=
  Handed H ⟨coreRV64GetTransactionSigOpCostBase, r, m⟩ (F ++ [(r 2 - 65760#64, 65760)])
    fun q heap => q 10 = BitVec.ofNat 64 n ∧ Through H (V.room (r 11)) F
      [(r 2 - 65760#64, 65760)] cost m heap ∧ ∃ F', Spread H m F F' ∧ V.holds (r 11) utxos F' heap

/-- The registers of the function. The cost so far is `n`. -/
structure TotalRegs (cell : Word) (n : Nat) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 112#64
  /-- The cost. -/
  u8 : u 8 = BitVec.ofNat 64 n
  /-- The flags. -/
  u9 : u 9 = r 12
  /-- The view. -/
  u18 : u 18 = r 11
  /-- The address of the guard. -/
  u22 : u 22 = cell
  /-- The transaction. -/
  u25 : u 25 = r 10
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 26, 27] u r

set_option maxRecDepth 65536 in
/-- The end of the function. -/
theorem totalEnd (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 65760#64, 65760))
    (now : Viewing V lib cell r (r 2 - 65760#64, 65760) (r 11) utxos F m spent F' heap)
    (few : spent ≤ cost) (regs : TotalRegs cell n r u) :
    Leads p lib ⟨coreRV64GetTransactionSigOpCostBase + 184#64, u, heap⟩
      (TotalBack V r utxos F cost n m) := by
  have code' := now.saved.code .getTransactionSigOpCost
  obtain ⟨host, _, _, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, sg⟩ := id now.saved
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  obtain ⟨u2, u8, u9, u18, u22, u25, kept⟩ := regs
  replace now := fun _ : Unit => now
  rv_run code'
  rv_run code'
  refine handed_back link rfl ?_ ?_
    (now ()).step.keeps ⟨?_, (now ()).step.less (fun _ => V.room_less) few, F',
    (now ()).grown, (now ()).view⟩
  · rv_fact
  · rv_keeps
  · rv_fact

/-- The function is at the offset `o`, the inputs start at `b` and the cost so far is `n`. -/
def TotalAt (V : CoinView p H) (lib : Library) (cell : Word) (r : Nat → Word) (b : Word)
    (tx : Tx) (utxos : UtxoSet) (F : List (Word × Nat)) (m : Memory) (o : Word) (n spent : Nat) :
    State → Prop :=
  Reached (coreRV64GetTransactionSigOpCostBase + o) fun u heap => TotalRegs cell n r u ∧
    u 11 = b ∧ u 12 = b + BitVec.ofNat 64 (104 * tx.body.inputs.val.length) ∧
    ∃ F', Viewing V lib cell r (r 2 - 65760#64, 65760) (r 11) utxos F m spent F' heap

end BtcLean.Impl.ISA.RV64.Chain
