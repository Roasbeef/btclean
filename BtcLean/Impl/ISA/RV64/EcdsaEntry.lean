import BtcLean.Impl.ISA.RV64.EcdsaSlice

/-!
  # The entry of the RV64 ECDSA verification

  This module states the condition of one call at arbitrary addresses.
-/

namespace BtcLean.Impl.ISA.RV64.Ecdsa

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Digest (Service)

/-- The state at the entry, with everything that the call relies on. -/
structure Entry (p : Permissions) (H : GoHeap) (V : Service) (c : Call)
    (key der msg : List UInt8) (s : State) : Prop where
  /-- Execution is at the first instruction. -/
  pc : s.pc = btcdRV64ECDSAVerifyBase
  /-- The return link. -/
  back : s.regs 1 = c.back
  /-- The link is even. -/
  even : c.back &&& ~~~1 = c.back
  /-- The caller's stack pointer. -/
  stack : s.regs 2 = c.sp
  /-- The goroutine. -/
  thread : s.regs 27 = c.thread
  /-- The stack is aligned. -/
  aligned : c.sp.toNat % 8 = 0
  /-- The stack area is available. -/
  held : (c.area V).Held p H
  /-- The runtime's view of the stack. -/
  used : (c.area V).Used H s.mem
  /-- The stack bound of the goroutine can be read. -/
  guard : (c.thread + 16).toNat % 8 = 0 ∧ Span ((c.area V).Input p H s.mem) (c.thread + 16) 8
  /-- The stack has room. -/
  bound : (readLE s.mem (c.thread + 16) 8).toNat + V.depth ≤ c.sp.toNat
  /-- The write barrier flag can be read and is off. -/
  barrier : Span ((c.area V).Input p H s.mem) btcdRV64Barrier 4 ∧
    readLE s.mem btcdRV64Barrier 4 = 0
  /-- The first instructions are loaded and executable. -/
  code : TextAccess p btcdRV64ECDSAVerifyBase btcdRV64ECDSAVerify.size ∧
    Mapped btcdRV64ECDSAVerifyBase btcdRV64ECDSAVerify s.mem
  /-- The code and the constants of the package are in place. -/
  image : ∀ x, V.image x → (c.area V).Input p H s.mem x ∧ s.mem x = V.bytes x
  /-- The public key. -/
  keyAt : Slice ((c.area V).Input p H s.mem) s.mem (s.regs 10) (s.regs 11) (s.regs 12) key
  /-- The signature without its hash type. -/
  derAt : Slice ((c.area V).Input p H s.mem) s.mem (s.regs 13) (s.regs 14) (s.regs 15) der
  /-- The digest. -/
  msgAt : Slice ((c.area V).Input p H s.mem) s.mem (s.regs 16) (s.regs 17) (s.regs 8) msg
  /-- The digest has 32 bytes. -/
  size : msg.length = 32
  /-- The two inputs come from the script stack. -/
  limit : key.length ≤ 520 ∧ der.length < 520
  /-- The heap has room. -/
  room : V.fee ≤ H.room s.mem

end BtcLean.Impl.ISA.RV64.Ecdsa
