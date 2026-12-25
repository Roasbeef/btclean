import BtcLean.Crypto.Hash160
import BtcLean.Impl.ISA.GoHeap

/-!
  # The return of scriptcrypto.Hash160 on RV64

  The result is a 20-byte array, which the Go ABI places on the stack of the
  caller. This record contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The return of Hash160 on the byte list `bytes`. The call takes at most
`fee` from the room of the heap. -/
structure Hash160Reply (H : GoHeap) (bytes : List UInt8) (fee : Nat) (s t : State) : Prop where
  /-- Execution resumes at the link. -/
  pc : t.pc = s.regs 1
  /-- The stack pointer is unchanged. -/
  stack : t.regs 2 = s.regs 2
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = s.regs 27
  /-- The result area holds the digest. -/
  digest : ∀ i, i < 20 →
    t.mem (s.regs 2 + word 8 + word i) = ((BtcLean.Hash160.hash160 bytes).getD i 0).toBitVec
  /-- The bytes in use stay in use. -/
  grown : H.Grown fee s.mem t.mem
  /-- Bytes in use outside the records, the unused stack and the room for the
  result and the arguments are unchanged. -/
  kept : ∀ x, H.Safe (s.regs 2) s.mem x → 48 ≤ (x - (s.regs 2 + word 8)).toNat →
    t.mem x = s.mem x

end BtcLean.Impl.ISA.RV64
