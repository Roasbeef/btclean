import BtcLean.Impl.ISA.BlockImages.CoreBlockAMD64
import BtcLean.Impl.ISA.RV64.Chain.StateInvalid
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # The frame of `ValidationState::Invalid` in Core on x86-64

  The binary has one copy of the function for blocks and one for transactions.
  The compiler inlined one of the two string assignments. The copy for blocks
  has the inlined code for the reason, and the copy for transactions has it for
  the message. The definitions name the places in the code and on the stack
  where the copies differ.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Invalid

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (InvalidCopy)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The linked address of a copy. -/
def base : InvalidCopy → Word
  | .block => coreAMD64BlockInvalidBase
  | .tx => coreAMD64TxInvalidBase

/-- The size of the frame. -/
def size : InvalidCopy → Word
  | .block => 88#64
  | .tx => 72#64

/-- The offset of the string in the state that the inlined code writes. -/
def slot : InvalidCopy → Word
  | .block => 8#64
  | .tx => 40#64

/-- The start of the inlined code. -/
def start : InvalidCopy → Word
  | .block => 52#64
  | .tx => 66#64

/-- The request for a block. -/
def request : InvalidCopy → Word
  | .block => 188#64
  | .tx => 180#64

/-- The copy of the text. -/
def copy : InvalidCopy → Word
  | .block => 245#64
  | .tx => 227#64

/-- The store of the length. -/
def finish : InvalidCopy → Word
  | .block => 94#64
  | .tx => 101#64

/-- The end of the inlined code. -/
def done : InvalidCopy → Word
  | .block => 104#64
  | .tx => 111#64

/-- The registers `u` and the memory `heap` inside the function that was entered
with the registers `r` and the memory `m`. -/
structure Frame (c : InvalidCopy) (p : Permissions) (fs : Word) (r : Nat → Word) (m : Memory)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The code. -/
  code : Linked p CoreBlockAMD64.image heap
  /-- The state. -/
  u3 : u 3 = r 7
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - size c
  /-- The message waits for its call. -/
  u15 : c = .block → u 15 = r 1
  /-- The direction flag is clear. -/
  forward : Forward u
  /-- The return address. -/
  link : readLE heap (r 4) 8 = readLE m (r 4) 8
  /-- The caller's R15. -/
  s15 : readLE heap (r 4 - 8#64) 8 = r 15
  /-- The caller's R14. -/
  s14 : readLE heap (r 4 - 16#64) 8 = r 14
  /-- The caller's R13. -/
  s13 : readLE heap (r 4 - 24#64) 8 = r 13
  /-- The caller's R12. -/
  s12 : readLE heap (r 4 - 32#64) 8 = r 12
  /-- The caller's RBP. -/
  s5 : readLE heap (r 4 - 40#64) 8 = r 5
  /-- The caller's RBX. -/
  s3 : readLE heap (r 4 - 48#64) 8 = r 3
  /-- The copy of the guard. -/
  sg : readLE heap (r 4 - 64#64) 8 = readLE heap (fs + 40#64) 8

/-- The frame after steps that keep the stack. -/
scoped macro (name := frameTactic) "x_frame" : tactic => `(tactic| (constructor <;> first
  | (simp only [size]; x_fact; done) | exact fun eq => InvalidCopy.noConfusion eq
  | (refine fun (eq : _ = InvalidCopy.block) => ?_; clear eq; x_fact) | x_fact))

end BtcLean.Impl.ISA.X86.Chain.Invalid
