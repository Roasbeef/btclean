import BtcLean.Impl.ISA.RV64.OpCheckSigCall
import BtcLean.Impl.ISA.StackInput
import BtcLean.Impl.ISA.StackPush

/-!
  # The free slot of the main stack for the result of the RV64 CHECKSIG opcode
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

/-- The main stack holds `d` items and has a free slot. -/
structure Room (p : Permissions) (main : Word) (c : Call) (d : Nat) (m : Memory) : Prop where
  /-- The header of the main stack. -/
  header : SliceAt m (c.vm + 288) main (word d) (word c.rows)
  /-- There is a free slot. -/
  space : d < c.rows
  /-- The array is not too large. -/
  wide : c.rows < 2 ^ 31
  /-- The engine can be written, and the write barrier lies elsewhere. -/
  engine : Span p.writable c.vm 440 ∧ DisjointRead c.vm 440 btcdRV64Barrier 4
  /-- The free slot can be written, it is aligned, and the barrier lies
  elsewhere. -/
  slot : Span p.writable (StackPush.slot main d) 24 ∧ (StackPush.slot main d).toNat % 8 = 0 ∧
    DisjointRead (StackPush.slot main d) 24 btcdRV64Barrier 4
  /-- The barrier word is aligned. -/
  barrier : btcdRV64Barrier.toNat % 4 = 0

end BtcLean.Impl.ISA.RV64.OpCheckSig
