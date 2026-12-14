import BtcLean.Impl.ISA.X86.EngineWitnessRipemdFrame
import BtcLean.Impl.ISA.RipemdReply

/-!
  # The x86-64 RIPEMD-160 Write service

  Checked claims:
  * Write accepts the reached 32-byte slice at the actual caller
    link and updates only the context, argument spills and scratch.
  * The selected call supplies the linked text, initialized receiver,
    disjoint input and all permissions required by this service.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.ISA.Scan (Framed)
variable {u back t w : State}

/-- The wrapper supplies a readable and writable state, a separate
input slice, the real caller slots and a mapped Write entry. -/
def WriteRequest (w : State) : Prop :=
  w.pc = btcdAMD64RipemdWriteBase ∧
    Loaded live old w.mem btcdAMD64RipemdWriteBase btcdAMD64RipemdWrite
      (UserSpan permissions.executable btcdAMD64RipemdWriteBase btcdAMD64RipemdWrite.size) ∧
    w.regs 4 = methodBase ∧
    readLE w.mem (w.regs 4) 8 = btcdAMD64Ripemd160Base + 156 ∧
    UserSpan permissions.readable (w.regs 4) 8 ∧
    UserSpan permissions.writable 0x7000 (shaScratch (w.regs 4)) ∧
    UserSpan permissions.writable (w.regs 4 + 8) 24 ∧
    Ripemd.Initial w.mem (w.regs 0) ∧
    UserSpan permissions.readable (w.regs 0) 104 ∧
    UserSpan permissions.writable (w.regs 0) 104 ∧
    w.regs 1 = 32 ∧ w.regs 7 = 32 ∧
    UserSpan permissions.readable (w.regs 3) 32 ∧
    DisjointRead (w.regs 0) 104 (w.regs 3) 32

/-- The checked caller meets the Write preconditions on its actual registers. -/
theorem WriteAt.request (run : WriteAt m sig signature key u back t w) : WriteRequest w := by
  obtain ⟨_, call, _, code, _⟩ := run
  refine ⟨call.pc, code.write, call.top, call.link, ?_, ?_, ?_, call.init, ?_, ?_,
    call.size.1, call.size.2, ?_, ?_⟩
  · rw [call.top]
    exact readable (by decide)
  · rw [call.top]
    exact writable (by decide) (by decide)
  · rw [call.top]
    exact writable (by decide) (by decide)
  · rw [call.ctx]
    exact readable (by decide)
  · rw [call.ctx]
    exact writable (by decide) (by decide)
  · rw [call.src]
    exact readable (by decide)
  rw [call.ctx, call.src]
  exact separate (by decide) (by decide) (by decide)

/-- The method buffers the incoming message, updates both counters
and spills its receiver, data pointer and length at SP+8 through +31. -/
def writeEffect (scratch : Memory) (w : State) : Memory :=
  methodHeap scratch (Ripemd.write w.mem (w.regs 0) (w.regs 3) (w.regs 1))
    (w.regs 4) 8 (w.regs 0) (w.regs 3) (w.regs 1)

/-- The modeled Write service returns the number of bytes
buffered and a nil error. It uses only the incoming state and scratch. -/
def writeReply (scratch : Memory) (w : State) : Option State :=
  if w.pc = btcdAMD64RipemdWriteBase ∧
      readLE w.mem (w.regs 4) 8 = btcdAMD64Ripemd160Base + 156 ∧
      w.regs 1 = 32 ∧ w.regs 7 = 32 ∧
      readLE w.mem (w.regs 0 + 88) 8 = 0 ∧ readLE w.mem (w.regs 0 + 96) 8 = 0 then
    some (methodReturn w (writeEffect scratch w) (w.regs 1) 0 0)
  else none

/-- The actual link, size, capacity and zero counters select the
modeled Write response regardless of private stack contents. -/
theorem WriteCall.reply (call : WriteCall key t w) (scratch : Memory) :
    writeReply scratch w = some (methodReturn w (writeEffect scratch w) (w.regs 1) 0 0) :=
  ite_eq_left ⟨call.pc, call.link, call.size.1, call.size.2, call.init.2.2.2.2.2⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
