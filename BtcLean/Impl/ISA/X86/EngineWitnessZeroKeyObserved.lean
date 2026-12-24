import BtcLean.Impl.ISA.Spend.ZeroKeyFault
import BtcLean.Impl.ISA.X86.EngineWitnessZeroKeyDerReturn
import BtcLean.Impl.ISA.X86.EngineWitnessZeroKeyParserReturn

/-!
  # The btcd x86-64 error interface after an empty key

  The comparison runs before CHECKSIG, which tests the signature length
  before the encoding check. The returned interface distinguishes the
  mismatched commitment, an encoding error and a false stack top.

  Checked claims:
  * Each checked epilogue returns the appropriate error fields and verdict.
  * The original stack, frame, Go thread, TLS and caller memory survive.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory)
open Spend SpendImages Tokenizer TokenizerImages
open RV64.EngineWitness (Segment old live window)
open X86.NewEngine X86.Execute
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
  /-- The caller regains its stack and base pointer. -/
  top : out.regs 4 = old + 208 ∧ out.regs 5 = 0x7318
  /-- The original thread, TLS and zero vector are restored. -/
  abi : out.regs 14 = 0x6000 ∧ out.fsBase = 0 ∧ out.regs 46 = 0 ∧ out.regs 47 = 0
  /-- The returned interface has the linked script error type. -/
  tag : out.regs 0 = btcdAMD64ErrorITabBase
  /-- The type table retains the original linked bytes. -/
  table : Btcd.RiscV.Text.Mapped btcdAMD64ErrorITabBase btcdAMD64ErrorITab out.mem
  /-- The original comparison and encoding results determine the error fields. -/
  fields : if Hash160.hash160 [] = hash then
      match zeroKeyFault flags signature with
      | none => ErrorAt out.mem (out.regs 3) 10 0xad607b 44
      | some fault =>
        ErrorAt out.mem (out.regs 3) (word fault.code) fault.message.2.1 fault.message.2.2
    else ErrorAt out.mem (out.regs 3) 21 (window 6) 21
  /-- The protected caller memory is intact. -/
  kept : Core.Heap.Preserved live old 296 m out.mem
  /-- The caller tests the returned interface against nil. -/
  verdict : (out.regs 0 == 0) = ok

/-- A mismatched commitment exposes the original ErrEqualVerify box. -/
theorem Mismatch.observedZeroKey
    (rejected : Mismatch m sig hash signature ⟨op, []⟩ s z left right out)
    (different : Hash160.hash160 [] ≠ hash) (flags : Script.Flags) :
    ZeroKeyObserved m flags hash signature out false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, pc, sp, bp, g, fs, lo, hi, tag, _, verdict, table,
    fields, _⟩ := rejected.path
  exact ⟨pc, ⟨sp, bp⟩, ⟨g, fs, lo, hi⟩, tag, table,
    by rw [ite_eq_right different]; exact fields, rejected.kept, verdict⟩

/-- A false top item after the hash and encoding checks exposes ErrEvalFalse. -/
theorem ZeroKeyObserved.ofFalse
    (same : Hash160.hash160 [] = hash) (allowed : zeroKeyFault flags signature = none)
    (rejected : X86.Execute.Rejected live m old 0 (window 0) 0x7318 0x5000 0x6000 false out) :
    ZeroKeyObserved m flags hash signature out false := by
  obtain ⟨pc, sp, bp, g, fs, lo, hi, tag, _, table, fields, _, kept, verdict⟩ := rejected
  refine ⟨pc, ⟨sp, bp⟩, ⟨g, fs, lo, hi⟩, tag, table, ?_, kept, verdict⟩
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

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
