import BtcLean.Impl.ISA.RV64.EcdsaEntry

/-!
  # The interface of the RV64 ECDSA verification

  btcd verifies a signature with one call into its secp256k1 package. The
  instructions of that package stay outside the proof. This module states the
  condition of one call and its result, at arbitrary addresses.

  Checked claims:
  * The interface names the bytes that the call may read, must leave alone and
    may write.
-/

namespace BtcLean.Impl.ISA.RV64.Ecdsa

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Digest (Service)

/-- The state after the return. -/
structure Reply (H : GoHeap) (V : Service) (c : Call) (key der msg : List UInt8) (m : Memory)
    (t : State) : Prop where
  /-- Execution is at the return link. -/
  pc : t.pc = c.back
  /-- The stack pointer is unchanged. -/
  stack : t.regs 2 = c.sp
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = c.thread
  /-- The low byte of the result register is the verdict. -/
  bit : t.regs 10 &&& 0xff =
    if Secp256k1.Ecdsa.verifyEncoded false key der msg then 1 else 0
  /-- At most the fee was taken from the heap. -/
  grown : H.Grown V.fee m t.mem
  /-- Safe bytes outside the argument slots are unchanged. The caller's link
  slot is such a byte. -/
  kept : ∀ x, H.Safe c.sp m x → 72 ≤ (x - (c.sp + 8)).toNat → t.mem x = m x

/-- The library runs every admitted call to such a return. -/
def Verifies (p : Permissions) (lib : Library) (H : GoHeap) (V : Service) : Prop :=
  ∀ (c : Call) (key der msg : List UInt8) (s : State), Entry p H V c key der msg s →
    Served p lib (Reply H V c key der msg s.mem) s

end BtcLean.Impl.ISA.RV64.Ecdsa
