import BtcLean.Impl.ISA.RV64.Chain.CheckInputs.Values
import BtcLean.Impl.ISA.X86.Chain.CheckInputs.Regs

/-!
# The loop of `CheckTxInputs` on x86-64

The registers and the memory in front of an input, and after the last one.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (FirstMature Watching firstValue)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {H : Heap (UserData p)}

/-- The registers in the loop. -/
structure FeeLoopRegs (i total height : Nat) (r u : Nat → Word) : Prop where
  /-- The registers of every part. -/
  regs : FeeRegs r u
  /-- The transaction. -/
  u3 : u 3 = r 7
  /-- The maximum amount. -/
  u5 : u 5 = 2100000000000000#64
  /-- The height of the block. -/
  u13 : u 13 = BitVec.ofNat 64 height
  /-- The index. -/
  u14 : u 14 = BitVec.ofNat 64 i
  /-- The amounts so far. -/
  u15 : u 15 = BitVec.ofNat 64 total

/-- The two words of local data: the state that records a rejection, and the result of
`HaveInputs`. -/
def FeeLocal (r : Nat → Word) (heap : Memory) : Prop :=
  readLE heap (r 4 - 760#64) 8 = r 6 ∧ readLE heap (r 4 - 728#64) 1 = 1#64

/-- The loop is in front of the input `i`. -/
def FeeLoop (V : CoinView p H) (fs : Word) (r : Nat → Word) (b : Word) (tx : Tx)
    (utxos : UtxoSet) (height : Nat) (F : List (Word × Nat)) (m : Memory) (i : Nat) :
    State → Prop :=
  Reached (coreAMD64CheckTxInputsBase + 185#64) fs fun u heap =>
    FeeLoopRegs i (firstValue utxos tx i) height r u ∧ u 7 = b ∧ u 6 = BitVec.ofNat 64 i ∧
    firstValue utxos tx i ≤ Consensus.maxMoney ∧ FirstMature utxos tx height i ∧
    FeeSaved p fs r m heap ∧ FeeLocal r heap ∧
    ∃ F', Watching V (r 4 - 66344#64, 66344) (r 2) utxos F m
      (tx.body.inputs.val.length * V.cost + i * V.cost) F' heap

/-- The state after the loop. -/
def FeeSummed (V : CoinView p H) (fs : Word) (r : Nat → Word) (tx : Tx) (utxos : UtxoSet)
    (height : Nat) (F : List (Word × Nat)) (m : Memory) : State → Prop :=
  FeeAt V fs r utxos F m 1740#64 (2 * (tx.body.inputs.val.length * V.cost)) fun u _ _ =>
    u 1 = 1#64 ∧ u 3 = r 6 ∧ u 14 = r 7 ∧
      u 15 = BitVec.ofNat 64 (firstValue utxos tx tx.body.inputs.val.length) ∧
      firstValue utxos tx tx.body.inputs.val.length ≤ Consensus.maxMoney ∧
      FirstMature utxos tx height tx.body.inputs.val.length

end BtcLean.Impl.ISA.X86.Chain
