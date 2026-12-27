import BtcLean.Impl.ISA.Core.StackVector
import BtcLean.Impl.ISA.RV64.CoreReader
import BtcLean.Impl.ISA.RV64.CoreVectorStorage

/-!
  # The call that reads one token on RV64

  EvalScript passes the iterator, the opcode and the payload vector to
  GetScriptOp. The iterator is at 208, the opcode at 204 and the vector at
  312 above the stack pointer.

  Checked claims:
  * This module only states the conditions of the call.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

/-- What the reader needs from its caller's frame and from the script. -/
structure TokenCall (p : Permissions) (H : Heap (Data p)) (sp : Word) (g : Nat → Word)
    (m : Memory) (back ptr old : Word) (cap : Nat) (prev bytes : List UInt8) (u : State) :
    Prop where
  /-- The call. -/
  call : Calling sp g m coreRV64GetOpBase back u
  /-- The return address is even. -/
  even : back.toNat % 2 = 0
  /-- The first argument is the iterator. -/
  iter : u.regs 10 = sp + 208#64
  /-- The second argument is the end of the script. -/
  stop : u.regs 11 = ptr + word bytes.length
  /-- The third argument is the opcode. -/
  opcode : u.regs 12 = sp + 204#64
  /-- The fourth argument is the payload vector. -/
  vector : u.regs 13 = sp + 312#64
  /-- The iterator points to the rest of the script. -/
  cursor : readLE u.mem (sp + 208#64) 8 = ptr
  /-- The vector holds the previous payload. -/
  payload : ByteVector u.mem (sp + 312#64) old cap prev
  /-- The script can be read. -/
  read : Span p.readable ptr bytes.length
  /-- The script is short. -/
  small : bytes.length ≤ 4000000
  /-- The script is not in the frame. -/
  gap : DisjointRead (sp - BitVec.ofNat 64 65776) (65776 + 1744) ptr bytes.length
  /-- Nor in the block of the vector. -/
  apart : ∀ b ∈ scriptBlocks old cap, Apart b (ptr, bytes.length)
  /-- The script bytes are in use. -/
  owned : H.Owned u.mem ptr bytes.length
  /-- The script bytes. -/
  data : ShaReply.argument u.mem ptr (word bytes.length) = bytes

end BtcLean.Impl.ISA.RV64.CoreEval
