import BtcLean.Impl.ISA.Core.StackVector
import BtcLean.Impl.ISA.X86.CheckSigReader
import BtcLean.Impl.ISA.X86.CheckSigVectorStorage

/-!
  # The call that reads one token

  EvalScript passes the iterator, the opcode and the payload vector to
  GetScriptOp.

  Checked claims:
  * This module only states the conditions of the call.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

/-- What the reader needs from its caller's frame and from the script. -/
structure TokenCall (p : Permissions) (H : Heap (Data p)) (fs sp : Word) (g : Nat → Word)
    (m : Memory) (back ptr old : Word) (cap : Nat) (prev bytes : List UInt8) (u : State) :
    Prop where
  /-- The call. -/
  call : Calling sp fs g m coreAMD64GetOpBase back u
  /-- The direction flag is clear. -/
  direction : u.directionFlag = false
  /-- The first argument is the iterator. -/
  iter : u.regs 7 = sp + 184#64
  /-- The second argument is the end of the script. -/
  stop : u.regs 6 = ptr + word bytes.length
  /-- The third argument is the opcode. -/
  opcode : u.regs 2 = sp + 180#64
  /-- The fourth argument is the payload vector. -/
  vector : u.regs 1 = sp + 288#64
  /-- The iterator points to the rest of the script. -/
  cursor : readLE u.mem (sp + 184#64) 8 = ptr
  /-- The vector holds the previous payload. -/
  payload : ByteVector u.mem (sp + 288#64) old cap prev
  /-- The script can be read. -/
  read : UserSpan p.readable ptr bytes.length
  /-- The script is short. -/
  small : bytes.length ≤ 4000000
  /-- The script is not in the frame. -/
  gap : DisjointRead (sp - BitVec.ofNat 64 65760) (65760 + 1856) ptr bytes.length
  /-- Nor in the block of the vector. -/
  apart : ∀ b ∈ scriptBlocks old cap, Apart b (ptr, bytes.length)
  /-- The script bytes are in use. -/
  owned : H.Owned u.mem ptr bytes.length
  /-- The script bytes. -/
  data : ShaReply.argument u.mem ptr (word bytes.length) = bytes

end BtcLean.Impl.ISA.X86.Interpreter
