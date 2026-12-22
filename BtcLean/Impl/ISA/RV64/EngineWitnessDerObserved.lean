import BtcLean.Impl.ISA.RV64.EngineWitnessDerDispatch

/-!
  # The typed error visible to the RV64 Execute caller

  The public nil test reads the interface returned by the linked execution.
  Keep the message length, address and specific error code alongside it.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash
open TokenizerImages

set_option maxRecDepth 65536

variable {i count : Nat} {signature key : Script.Token} {method : UInt8}
  {m : Memory} {a s t u v z : State} {flags : Script.Flags}
  {fault : DerFailure} {d q r c p e y result final : State} {scratch temp : Memory}
  {sig h : List UInt8}

/-- Execute returns to its caller with the exact script error and the
Boolean observed by testing the original interface against nil. -/
structure DerObserved (m : Memory) (fault : DerFailure) (final : State) (verdict : Bool) :
    Prop where
  /-- Control is back at the original public caller. -/
  pc : final.pc = 0x5000
  /-- The caller regains its stack. -/
  top : final.regs 2 = old + 200
  /-- The original goroutine is restored. -/
  abi : final.regs 27 = 0x6000
  /-- The interface returned by CHECKSIG reaches the public caller. -/
  pair : final.regs 10 = btcdRV64ErrorITabBase ∧ final.regs 11 = window 5
  /-- The public nil test returns the recorded Boolean. -/
  rejected : (final.regs 10 == 0) = verdict
  /-- The returned type is backed by the original table image. -/
  table : Btcd.RiscV.Text.Mapped btcdRV64ErrorITabBase btcdRV64ErrorITab final.mem
  /-- The error retains the specific code, message pointer and length. -/
  fields : ErrorAt final.mem (final.regs 11) (word fault.code) fault.message.1 fault.message.2.2
  /-- Caller data outside the private frame remain available. -/
  kept : Core.Heap.Preserved live old 296 m final.mem

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
