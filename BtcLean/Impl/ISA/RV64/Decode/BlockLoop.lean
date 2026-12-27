import BtcLean.Impl.ISA.RV64.Decode.BlockHeld
import BtcLean.Impl.ISA.RV64.Decode.HeaderIn

/-!
  # The state of the loop in btcd's block reader
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BlockRules
open Go

/-- The budget for `left` more transactions in the input `bs`, when the last chunk of the script
buffer has `size` bytes. -/
def blockBudget (G : Program) (size : Nat) (bs : List UInt8) (left : Nat) : Nat :=
  climb G size + 8 * (bs.length * G.fee) + 64 * bs.length + 8 * (left * G.fee) + 22 * G.fee

/-- The function has read the transactions `txs` with the objects `N`, and its budget is enough
for `left` more transactions. The input that is left is `bs`. -/
structure BlockLoop (G : Program) (S : Given) (r : Nat → Word) (m₀ : Memory) (A : Activation)
    (given : List (Word × Nat)) (p a d : Word) (n : Nat) (h : BlockHeader) (txs : List Tx)
    (s : Arena) (N : List (Word × Nat)) (left k : Nat) (heap : Memory) (bs : List UInt8) : Prop
    extends BlockHeld G S r m₀ A given p a d n s N k heap where
  /-- The header. -/
  header : HeaderIn heap (r 10) h
  /-- The address of the array. -/
  ptr : readLE heap (r 10 + 104#64) 8 = d
  /-- The number of transactions in the block. -/
  len : readLE heap (r 10 + 112#64) 8 = BitVec.ofNat 64 txs.length
  /-- The room in the array. -/
  cap : readLE heap (r 10 + 120#64) 8 = BitVec.ofNat 64 n
  /-- The transactions. -/
  items : ∀ i, ∀ lt : i < txs.length,
    TxAt G (S.keep heap N) (readLE heap (d + BitVec.ofNat 64 (8 * i)) 8) txs[i]
  /-- The reader. -/
  buffer : BufferAt G S heap (r 12) bs
  /-- There are not too many transactions. -/
  few : n ≤ 400001
  /-- The input is not too long. -/
  short : bs.length ≤ 4000000
  /-- There is enough room in the heap. -/
  budget : blockBudget G s.size bs left ≤ k

end BtcLean.Impl.ISA.RV64.Decode
