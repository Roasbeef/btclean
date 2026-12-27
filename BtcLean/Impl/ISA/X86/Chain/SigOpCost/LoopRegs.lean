import BtcLean.Impl.ISA.RV64.Chain.SigOpCost.LoopRegs
import BtcLean.Impl.ISA.X86.Chain.SigOpCost.TotalHash

/-!
# The loop of `GetTransactionSigOpCost` on x86-64

The numbers that the loop adds up are those of the RV64 proof.

Checked claims:

* `costNext`: after an input the function returns the cost, or it goes on with the
  next input.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (add_sub_cancel_word costSoFar cost_all count_rows inputRoom
  roomSoFar sumFirst_all totalRoom)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H}
  {fs b : Word} {r u : Nat → Word} {f g : Flags} {flags : Script.Flags} {tx : Tx}
  {utxos : UtxoSet} {coins : List Coin} {F F' : List (Word × Nat)} {i n : Nat} {m heap : Memory}

/-- The registers while the function works on the input `i`. -/
structure LoopRegs (i n : Nat) (r u : Nat → Word) : Prop where
  /-- The registers of the function. -/
  regs : TotalRegs n r u
  /-- The constant for the number of records. -/
  u15 : u 15 = 5675921253449092805#64
  /-- The index. -/
  u5 : u 5 = BitVec.ofNat 64 i

/-- The loop is in front of the input `i`. -/
def CostLoop (V : CoinView p H) (fs : Word) (r : Nat → Word) (b : Word) (flags : Script.Flags)
    (tx : Tx) (utxos : UtxoSet) (coins : List Coin) (F : List (Word × Nat)) (m : Memory)
    (i : Nat) : State → Prop :=
  Reached (coreAMD64GetTransactionSigOpCostBase + 112#64) fs fun u heap =>
    LoopRegs i (costSoFar flags coins tx i) r u ∧ u 2 = b ∧ u 1 = BitVec.ofNat 64 i ∧
      readLE heap (r 4 - 80#64) 8 = r 6 ∧
        ∃ F', Viewing V fs r 65736 (r 6) utxos F m (roomSoFar V coins tx i) F' heap

set_option maxRecDepth 65536 in
/-- The step to the next input. The witness count of the input `i` is in RAX. -/
theorem costNext (host : Host p lib fs) (total : TotalSite V r flags tx utxos coins F m)
    (plain : ¬tx.Coinbase) (lt : i < tx.body.inputs.val.length) (start : readLE m (r 7) 8 = b)
    (loop : LoopRegs i (costSoFar flags coins tx i) r u) (u0 : u 0 = BitVec.ofNat 64 n)
    (next : costSoFar flags coins tx i + n = costSoFar flags coins tx (i + 1))
    (slot : readLE heap (r 4 - 80#64) 8 = r 6)
    (now : Viewing V fs r 65736 (r 6) utxos F m (roomSoFar V coins tx (i + 1)) F' heap) :
    Leads p lib ⟨coreAMD64GetTransactionSigOpCostBase + 171#64, u, g, heap, fs⟩ fun t =>
      TotalBack V r f fs utxos F (totalRoom V coins tx) (tx.sigOpCost flags coins) m t ∨
      i + 1 < tx.body.inputs.val.length ∧
        CostLoop V fs r b flags tx utxos coins F m (i + 1) t := by
  have site := total.site
  obtain ⟨⟨u4, u12, u13, u14, df⟩, u15, u5⟩ := loop
  have small := site.count
  obtain ⟨header, s, first, last, room, rows⟩ := (site.object.frozen now.same).inputs
  have begin_ := site.object.inputs.header.first now.same 8 (by decide)
  obtain rfl : s = b := by rw [← first, begin_, start]
  clear begin_ rows
  obtain ⟨shown, fixed⟩ := header.user
  have code' := now.saved.code .getTransactionSigOpCost
  x_run code' 203 112
  rw [next_index (by omega)]
  simp only [add_sub_cancel_word, count_rows (k := 13) (i := 5675921253449092805)
    (n := tx.body.inputs.val.length) (by decide) (by omega)]
  have index : (BitVec.setWidth 32 (BitVec.ofNat 64 i + 1#64)).toNat = i + 1 := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [index, toNat_small (by omega), ← BitVec.ofNat_add, next]
  refine leads_branch (fun more => ?_) fun no => ?_
  · refine .done (.inr ⟨more, rfl, rfl, ⟨?_, by x_fact, by x_fact⟩, by x_fact, by x_fact, slot,
      F', now⟩)
    constructor <;> x_fact
  · have all : tx.body.inputs.val.length = i + 1 := by omega
    refine (totalEnd host site now (n := tx.sigOpCost flags coins) ?_ (by x_fact) (by x_fact)
      ?_).mono fun _ => .inl
    · rw [roomSoFar, totalRoom, ← sumFirst_all (f := inputRoom V), all]
    · rw [← cost_all plain, all]
      x_fact

end BtcLean.Impl.ISA.X86.Chain
