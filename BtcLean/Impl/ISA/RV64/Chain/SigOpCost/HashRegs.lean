import BtcLean.Impl.ISA.RV64.Chain.SigOpCost.HashStart

/-!
# The loop of `GetP2SHSigOpCount`

The registers and the memory in front of an input, and the numbers that the loop
adds up.

Checked claims:

* `add_counts`: the sum of two counts in 32 bit registers is the count of the sum.
* `name_regs`: a proof can use a name for the registers.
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
  {F F' : List (Word × Nat)} {i n spent cost : Nat} {m heap : Memory}

/-- A name for the registers. -/
theorem name_regs {pc : Word} {post : State → Prop}
    (k : ∀ w, w = r → Leads p lib ⟨pc, w, m⟩ post) : Leads p lib ⟨pc, r, m⟩ post := k r rfl

/-- The sum of two counts as 32 bit numbers. -/
theorem add_counts (n k : Nat) : BitVec.signExtend 64 (BitVec.setWidth 32
    (sx (word n) + sx (word k))) = sx (word (n + k)) := by
  unfold sx word
  rw [BitVec.ofNat_add]
  generalize BitVec.ofNat 64 n = x
  generalize BitVec.ofNat 64 k = y
  bv_decide

/-- The room that the function needs for one input. -/
def hashRoom (V : CoinView p H) (sig : List UInt8) (_ : Coin) (_ : List (List UInt8)) : Nat :=
  V.cost + 2 * sig.length

/-- The count of one input. -/
def hashTerm (sig : List UInt8) (coin : Coin) (_ : List (List UInt8)) : Nat :=
  inputPayToScriptHashSigOps sig coin

/-- The registers in front of the input `i`. The count so far is `n`. -/
structure HashRegs (cell b : Word) (i n : Nat) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 112#64
  /-- The transaction. -/
  u8 : u 8 = r 10
  /-- The view. -/
  u9 : u 9 = r 11
  /-- The mark of a spent coin. -/
  u18 : u 18 = 18446744073709551615#64
  /-- The size of an input record. -/
  u19 : u 19 = 104#64
  /-- The constant for the number of records. -/
  u20 : u 20 = 5675921253449092805#64
  /-- The count. -/
  u21 : u 21 = sx (word n)
  /-- The address of the guard. -/
  u22 : u 22 = cell
  /-- The index. -/
  u24 : u 24 = BitVec.ofNat 64 i
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 26, 27] u r

/-- The loop is in front of the input `i`. -/
def HashLoop (V : CoinView p H) (lib : Library) (cell : Word) (r : Nat → Word) (b : Word)
    (tx : Tx) (utxos : UtxoSet) (coins : List Coin) (F : List (Word × Nat)) (m : Memory) (i : Nat) :
    State → Prop :=
  Reached (coreRV64GetP2SHSigOpCountBase + 106#64) fun u heap =>
    HashRegs cell b i (sumFirst hashTerm coins tx i) r u ∧ u 13 = b ∧ u 14 = BitVec.ofNat 64 i ∧
    ∃ F', Viewing V lib cell r (r 2 - 65648#64, 65648) (r 11) utxos F m
      (sumFirst (hashRoom V) coins tx i) F' heap

end BtcLean.Impl.ISA.RV64.Chain
