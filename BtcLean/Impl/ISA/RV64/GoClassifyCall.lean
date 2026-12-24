import BtcLean.Impl.ISA.GoStack
import BtcLean.Impl.ISA.RV64.HashService
import BtcLean.Impl.ISA.SignatureImages

/-!
  # The entry of errors.As in RV64 CHECKSIG

  btcd passes the error of the verifier constructor and a pointer to a new
  script error. There are two kinds of errors: a script error in a heap
  object, and the fixed error that reports a failed parse.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Digest (Service)

/-- The stack area of the call: the stack below the caller, the caller's link
and four argument slots. -/
def classifyArea (E : Service) (sp : Word) : StackArea := ⟨sp, E.depth, 40⟩

/-- The state at the entry of errors.As, with everything that the call relies
on. -/
structure ClassifyCall (p : Permissions) (H : GoHeap) (E : Service) (sp thread back : Word)
    (tag value target : Word) (s : State) : Prop where
  /-- Execution is at the first instruction. -/
  pc : s.pc = btcdRV64ErrorsAsBase
  /-- The entry bytes are loaded. -/
  loaded : Mapped btcdRV64ErrorsAsBase btcdRV64ErrorsAs s.mem
  /-- The return link. -/
  link : s.regs 1 = back
  /-- The link is even. -/
  even : back &&& ~~~1 = back
  /-- The caller's stack pointer. -/
  stack : s.regs 2 = sp
  /-- The goroutine. -/
  goroutine : s.regs 27 = thread
  /-- The error. -/
  source : s.regs 10 = tag ∧ s.regs 11 = value
  /-- The pointer to the new script error and its type. -/
  pointer : s.regs 12 = btcdRV64ScriptErrorPointerTypeBase ∧ s.regs 13 = target
  /-- The error is a script error that the call may read, or the fixed
  error. -/
  known : (tag = btcdRV64ErrorITabBase ∧ value.toNat % 8 = 0 ∧
      Span ((classifyArea E sp).Input p H s.mem) value 24) ∨
    (tag = btcdRV64ErrorStringITabBase ∧ value = btcdRV64ECDSAParseErrorBase)
  /-- The stack area is available. -/
  held : (classifyArea E sp).Held p H
  /-- The runtime counts it as in use. -/
  used : (classifyArea E sp).Used H s.mem
  /-- The stack bound of the goroutine. -/
  guard : Span ((classifyArea E sp).Input p H s.mem) (thread + 16) 8
  /-- The stack has room. -/
  bound : (readLE s.mem (thread + 16) 8).toNat + E.depth ≤ sp.toNat
  /-- The new script error can be written. -/
  buffer : Span ((classifyArea E sp).Input p H s.mem) target 24 ∧
    Span p.writable target 24
  /-- The descriptor of its pointer type. -/
  type : Span ((classifyArea E sp).Input p H s.mem)
      btcdRV64ScriptErrorPointerTypeBase btcdRV64ScriptErrorPointerType.size ∧
    Mapped btcdRV64ScriptErrorPointerTypeBase btcdRV64ScriptErrorPointerType s.mem
  /-- The code and constants of the call. -/
  image : ∀ x, E.image x →
    (classifyArea E sp).Input p H s.mem x ∧ s.mem x = E.bytes x
  /-- The heap has room. -/
  room : E.fee ≤ H.room s.mem

end BtcLean.Impl.ISA.RV64
