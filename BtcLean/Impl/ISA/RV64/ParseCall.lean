import BtcLean.Impl.ISA.RV64.EcdsaCall
import BtcLean.Impl.ISA.SignatureImages
import BtcLean.Impl.ISA.Spend.KeyHashParses

/-!
  # The interface of the two RV64 parse calls

  btcd asks its secp256k1 package whether a public key and a signature parse
  before it builds a verifier. The instructions of that package stay outside
  the proof. This module states the condition of one such call and its result,
  at arbitrary addresses.

  Checked claims:
  * The interface names the bytes that the call may read, must leave alone and
    may write.
-/

namespace BtcLean.Impl.ISA.RV64.Ecdsa

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Digest (Service)

/-- The stack area of a parse call: the private stack below the caller, the
caller's link and three argument slots. -/
def Call.parseArea (c : Call) (V : Service) : StackArea := ⟨c.sp, V.depth, 32⟩

/-- The state at the entry, with everything that the call relies on. The
function is given by its address and its first instructions. -/
structure ParseEntry (p : Permissions) (H : GoHeap) (V : Service) (c : Call)
    (f : Word × Array (BitVec 8)) (bytes : List UInt8) (s : State) : Prop where
  /-- Execution is at the first instruction. -/
  pc : s.pc = f.1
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
  held : (c.parseArea V).Held p H
  /-- The runtime's view of the stack. -/
  used : (c.parseArea V).Used H s.mem
  /-- The stack bound of the goroutine can be read. -/
  guard : (c.thread + 16).toNat % 8 = 0 ∧
    Span ((c.parseArea V).Input p H s.mem) (c.thread + 16) 8
  /-- The stack has room. -/
  bound : (readLE s.mem (c.thread + 16) 8).toNat + V.depth ≤ c.sp.toNat
  /-- The write barrier flag can be read and is off. -/
  barrier : Span ((c.parseArea V).Input p H s.mem) btcdRV64Barrier 4 ∧
    readLE s.mem btcdRV64Barrier 4 = 0
  /-- The first instructions are loaded and executable. -/
  code : TextAccess p f.1 f.2.size ∧ Mapped f.1 f.2 s.mem
  /-- The code and the constants of the package are in place. -/
  image : ∀ x, V.image x → (c.parseArea V).Input p H s.mem x ∧ s.mem x = V.bytes x
  /-- The slice to parse. -/
  bytesAt : Slice ((c.parseArea V).Input p H s.mem) s.mem (s.regs 10) (s.regs 11) (s.regs 12)
    bytes
  /-- It comes from the script stack. -/
  limit : bytes.length ≤ 520
  /-- The heap has room. -/
  room : V.fee ≤ H.room s.mem

/-- The state after the return. -/
structure ParseReply (H : GoHeap) (V : Service) (c : Call) (answer : Bool) (m : Memory)
    (t : State) : Prop where
  /-- Execution is at the return link. -/
  pc : t.pc = c.back
  /-- The stack pointer is unchanged. -/
  stack : t.regs 2 = c.sp
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = c.thread
  /-- The low byte of the result register is the answer. -/
  bit : t.regs 10 &&& 0xff = if answer then 1 else 0
  /-- At most the fee was taken from the heap. -/
  grown : H.Grown V.fee m t.mem
  /-- Safe bytes outside the argument slots are unchanged. The caller's link
  slot is such a byte. -/
  kept : ∀ x, H.Safe c.sp m x → 24 ≤ (x - (c.sp + 8)).toNat → t.mem x = m x

/-- The library runs every admitted parse call to such a return. The key call
accepts the SEC1 encodings. The signature call accepts what the lax DER parser
reads as two scalars in range. -/
structure Parses (p : Permissions) (lib : Library) (H : GoHeap) (V : Service) : Prop where
  /-- The public key. -/
  key : ∀ (c : Call) (bytes : List UInt8) (s : State),
    ParseEntry p H V c (btcdRV64ECDSAPubKeyParsesBase, btcdRV64ECDSAPubKeyParses) bytes s →
      Served p lib (ParseReply H V c (Spend.keyParses bytes) s.mem) s
  /-- The signature without its hash type. -/
  signature : ∀ (c : Call) (bytes : List UInt8) (s : State),
    ParseEntry p H V c (btcdRV64ECDSASignatureParsesBase, btcdRV64ECDSASignatureParses) bytes s →
      Served p lib (ParseReply H V c (Spend.signatureParses bytes) s.mem) s

end BtcLean.Impl.ISA.RV64.Ecdsa
