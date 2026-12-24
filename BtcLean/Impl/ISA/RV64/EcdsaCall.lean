import BtcLean.Crypto.Secp256k1.Ecdsa
import BtcLean.Impl.ISA.GoStack
import BtcLean.Impl.ISA.RV64.DeletionState
import BtcLean.Impl.ISA.RV64.DoubleHash
import BtcLean.Impl.ISA.LegacyCheckImages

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

/-- The addresses of one call. -/
structure Call where
  /-- The caller's stack pointer. -/
  sp : Word
  /-- The current goroutine. -/
  thread : Word
  /-- The return link. -/
  back : Word

/-- The stack area of the call: the private stack below the caller, the
caller's link and nine argument slots. -/
def Call.area (c : Call) (V : Service) : StackArea := ⟨c.sp, V.depth, 80⟩

/-- A slice in three registers holds these bytes, which the call may read. -/
structure Slice (P : Word → Prop) (m : Memory) (ptr len cap : Word) (bytes : List UInt8) :
    Prop where
  /-- The length. -/
  size : len = word bytes.length
  /-- The slice fits its capacity, which is a valid Go slice capacity. -/
  room : bytes.length ≤ cap.toNat ∧ cap.toNat < 2 ^ 63
  /-- The bytes may be read. -/
  span : Span P ptr bytes.length
  /-- The bytes. -/
  bytes : Stored ptr bytes m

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
