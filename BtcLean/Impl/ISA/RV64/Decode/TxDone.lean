import BtcLean.Impl.ISA.RV64.Decode.TxMade
import BtcLean.Impl.ISA.RV64.Decode.TxState

/-!
  # A transaction that btcd has read

  Checked claims: this module only has a definition.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BlockRules
open Go

/-- The facts about the memory when the transaction reader returns no error. The structure at
`a` is the transaction `tx`, the script buffer is `t`, and the function made the ranges `N`.
The heap pays for the bytes that were read. -/
structure TxDone (G : Program) (S : Given) (m₀ heap : Memory) (a buf arena : Word)
    (old N : List (Word × Nat)) (cost spare : Nat) (tx : Tx) (rest : List UInt8) (t : Arena) :
    Prop where
  /-- The transaction. -/
  made : TxAt G (S.keep heap ((a, 64) :: N)) a tx
  /-- The new ranges. -/
  ranges : ArenaMade G m₀ heap arena old N t
  /-- The reader is behind the transaction. -/
  buffer : BufferAt G S heap buf rest
  /-- The room in the heap. -/
  room : G.heap.room m₀ + (climb G t.size + 8 * (rest.length * G.fee) + 64 * rest.length +
    spare) ≤ G.heap.room heap + cost + G.fee

end BtcLean.Impl.ISA.RV64.Decode
