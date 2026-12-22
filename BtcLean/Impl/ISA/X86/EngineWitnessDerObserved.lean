import BtcLean.Impl.ISA.X86.EngineWitnessDerDispatch

/-!
  # Observing a typed signature error in x86-64 Execute

  The error interface in the two result registers supplies both the public
  nil test and the address of the boxed object. The message is represented
  by its linked address and length. No message text is read here.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (live old window separate outside)
open RV64.NewEngine (Loaded)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8}
  {m : Memory} {a s t u v z : State} {flags : Script.Flags}

open TokenizerImages

variable {fault : DerFailure} {d q r c p e y result : State} {scratch temp : Memory}
  {sig h : List UInt8}

/-- Execute returns to its caller with the exact script error and the
Boolean observed by testing the original interface against nil. -/
structure DerObserved (m : Memory) (fault : DerFailure) (final : State) (verdict : Bool) :
    Prop where
  /-- Control is back at the original public caller. -/
  pc : final.pc = 0x5000
  /-- The caller regains its stack and base pointer. -/
  top : final.regs 4 = old + 208 ∧ final.regs 5 = 0x7318
  /-- The goroutine, thread-local base and zero vector are restored. -/
  abi : final.regs 14 = 0x6000 ∧ final.fsBase = 0 ∧ final.regs 46 = 0 ∧ final.regs 47 = 0
  /-- The interface returned by CHECKSIG reaches the public caller. -/
  pair : final.regs 0 = btcdAMD64ErrorITabBase ∧ final.regs 3 = window 5
  /-- The public nil test returns the recorded Boolean. -/
  rejected : (final.regs 0 == 0) = verdict
  /-- The returned type is backed by the original table image. -/
  table : Btcd.RiscV.Text.Mapped btcdAMD64ErrorITabBase btcdAMD64ErrorITab final.mem
  /-- The error retains the specific code, message pointer and length. -/
  fields : ErrorAt final.mem (final.regs 3) (word fault.code) fault.message.2.1 fault.message.2.2
  /-- Caller data outside the private frame remain available. -/
  kept : Core.Heap.Preserved live old 296 m final.mem

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
