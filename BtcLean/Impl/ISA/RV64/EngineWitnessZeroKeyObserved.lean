import BtcLean.Impl.ISA.Spend.ZeroKeyFault
import BtcLean.Impl.ISA.RV64.EngineWitnessZeroKeyParseDer
import BtcLean.Impl.ISA.RV64.EngineWitnessZeroKeyParserReturn
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagReject

/-!
  # The RV64 error object for an empty public key

  The hash check precedes all signature checks. The encoding check
  only runs for a nonempty signature when DERSIG is enabled.

  Checked claims:
  * Each of the three error paths preserves the live caller, restores
    its registers and returns the exact error through the Go interface.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State)
open Spend SpendImages Tokenizer TokenizerImages
open RV64.NewEngine RV64.Execute
open KeyHash

set_option autoImplicit false
set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature : Script.Token} {op : UInt8}
  {m left right scratch allocation assignment : Memory}
  {s z a out : State} {flags : Script.Flags}

/-- The public caller receives the precise error for the first failed
check in this invocation and reads the verdict from the returned tag. -/
structure ZeroKeyObserved (m : Memory) (flags : Script.Flags) (hash : List UInt8)
    (signature : Script.Token) (out : State) (ok : Bool) : Prop where
  /-- Control returns to Execute's caller. -/
  pc : out.pc = 0x5000
  /-- The caller regains its stack pointer. -/
  top : out.regs 2 = old + 200
  /-- The original goroutine register is restored. -/
  abi : out.regs 27 = 0x6000
  /-- The returned interface has the linked script error type. -/
  tag : out.regs 10 = btcdRV64ErrorITabBase
  /-- The type table retains the original linked bytes. -/
  table : Btcd.RiscV.Text.Mapped btcdRV64ErrorITabBase btcdRV64ErrorITab out.mem
  /-- The original comparison and encoding results determine the error fields. -/
  fields : if Hash160.hash160 [] = hash then
      match zeroKeyFault flags signature with
      | none => ErrorAt out.mem (out.regs 11) 10 0x5ae763 44
      | some fault =>
        ErrorAt out.mem (out.regs 11) (word fault.code) fault.message.1 fault.message.2.2
    else ErrorAt out.mem (out.regs 11) 21 (window 6) 21
  /-- The protected caller memory is intact. -/
  kept : Core.Heap.Preserved live old 296 m out.mem
  /-- The caller tests the returned interface against nil. -/
  verdict : (out.regs 10 == 0) = ok

/-- A mismatched commitment exposes the original ErrEqualVerify box. -/
theorem Mismatch.observedZeroKey
    (rejected : Mismatch m flags i sig hash signature ⟨op, []⟩ s z left right out)
    (different : Hash160.hash160 [] ≠ hash) :
    ZeroKeyObserved m flags hash signature out false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, pc, sp, g, tag, _, verdict, table,
    fields, _⟩ := rejected.path
  exact ⟨pc, sp, g, tag, table,
    by rw [ite_eq_right different]; exact fields, rejected.kept, verdict⟩

/-- A false top item after the hash and encoding checks exposes ErrEvalFalse. -/
theorem ZeroKeyObserved.ofFalse
    (same : Hash160.hash160 [] = hash) (allowed : zeroKeyFault flags signature = none)
    (rejected : PushReturned live m old (window 0) 0x5000 0x6000 0 false out) :
    ZeroKeyObserved m flags hash signature out false := by
  obtain ⟨pc, sp, g, reply, _, kept, verdict⟩ := rejected
  obtain ⟨tag, _, table, fields⟩ := id reply
  refine ⟨pc, sp, g, tag, table, ?_, kept, verdict⟩
  rw [ite_eq_left same, allowed]
  exact fields

/-- A classified encoding failure exposes that exact DER error at the public caller. -/
theorem DerObserved.zeroKey {fault : DerFailure} (rejected : DerObserved m fault out false)
    (same : Hash160.hash160 [] = hash) (bad : zeroKeyFault flags signature = some fault) :
    ZeroKeyObserved m flags hash signature out false := by
  refine ⟨rejected.pc, rejected.top, rejected.abi, rejected.pair.1, rejected.table,
    ?_, rejected.kept, rejected.rejected⟩
  rw [ite_eq_left same, bad]
  exact rejected.fields

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
