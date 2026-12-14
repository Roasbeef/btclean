import BtcLean.Impl.ISA.RV64.EngineWitnessRipemdFrame
import BtcLean.Impl.ISA.RipemdReply

/-!
  # The RV64 response at the pinned RIPEMD-160 Write method

  The modeled method reads only the reached machine state and
  the supplied scratch contents. The implementation of the
  cryptographic method is outside this proof.

  Checked claims:
  * The argument, receiver, return and permission contract holds
    at the call reached by the linked wrapper.
  * The modeled response uses the actual length and slice pointer
    to buffer 32 bytes and returns that count and a nil error.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)


variable {t w : State}

/-- Write has executable text, a fresh digest, the complete readable
input slice and stack space for its private frame and argument spills. -/
def WriteRequest (w : State) : Prop :=
  w.pc = btcdRV64RipemdWriteBase ∧
  Loaded live old w.mem btcdRV64RipemdWriteBase btcdRV64RipemdWrite
    (TextAccess permissions btcdRV64RipemdWriteBase btcdRV64RipemdWrite.size) ∧
  w.regs 1 = btcdRV64Ripemd160Base + 254 ∧ w.regs 2 = methodBase ∧
  w.regs 27 = 0x6000 ∧ readLE w.mem (w.regs 27 + 16) 8 = 0x7000 ∧
  0x7000 < (w.regs 2).toNat ∧
  Span permissions.writable 0x7000 methodScratch ∧
  Span permissions.writable (w.regs 2 + 8) 24 ∧
  Ripemd.Initial w.mem (w.regs 10) ∧
  Span permissions.readable (w.regs 10) 104 ∧ Span permissions.writable (w.regs 10) 104 ∧
  w.regs 12 = 32 ∧ w.regs 13 = 32 ∧ Span permissions.readable (w.regs 11) 32 ∧
  DisjointRead (w.regs 10) 104 (w.regs 11) 32

/-- The checked wrapper reaches Write with the stated access permissions
and the initial receiver disjoint from the input. -/
theorem WriteAt.request (run : WriteAt m sig signature key u back t w) : WriteRequest w := by
  obtain ⟨_, call, _, code, guard, _⟩ := run
  refine ⟨call.pc, code.write, call.link, call.top, call.thread, guard, ?_,
    writable (by decide) (by decide), ?_, call.init, ?_, ?_, call.size.1, call.size.2,
    call.access, ?_⟩
  · rw [call.top]
    decide
  · rw [call.top]
    exact writable (by decide) (by decide)
  · rw [call.ctx]
    exact readable (by decide)
  · rw [call.ctx]
    exact writable (by decide) (by decide)
  rw [call.ctx, call.src]
  exact separate (by decide) (by decide) (by decide)

/-- Write updates the received context and spills x10, x11 and x12
into the three words immediately above the wrapper's saved link. -/
def writeEffect (scratch : Memory) (w : State) : Memory :=
  methodHeap scratch (Ripemd.write w.mem (w.regs 10) (w.regs 11) (w.regs 12))
    (w.regs 2 + 8) (w.regs 10) (w.regs 11) (w.regs 12)

/-- Return the incoming count in x10 and a nil error in x11 and x12.
The guard checks the actual caller, slice size and empty counters. -/
def writeReply (scratch : Memory) (w : State) : Option State :=
  if w.pc = btcdRV64RipemdWriteBase ∧ w.regs 1 = btcdRV64Ripemd160Base + 254 ∧
      w.regs 2 = methodBase ∧ w.regs 12 = 32 ∧ w.regs 13 = 32 ∧
      readLE w.mem (w.regs 10 + 88) 8 = 0 ∧ readLE w.mem (w.regs 10 + 96) 8 = 0 then
    some (methodReturn w (writeEffect scratch w) (w.regs 12) 0 0)
  else none

/-- The actual calling state admits a reply for every possible scratch memory. -/
theorem WriteCall.reply (call : WriteCall key t w) (scratch : Memory) :
    writeReply scratch w = some (methodReturn w (writeEffect scratch w) (w.regs 12) 0 0) :=
  ite_eq_left ⟨call.pc, call.link, call.top, call.size.1, call.size.2, call.init.2.2.2.2.2⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
