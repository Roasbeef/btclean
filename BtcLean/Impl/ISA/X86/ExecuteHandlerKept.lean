import BtcLean.Impl.ISA.X86.ExecuteStepped

/-!
  # What the routine of an opcode keeps on x86-64

  This record lists the bytes that the callers of the routine need after its
  return. It contains no theorem.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

/-- The routine of an opcode keeps what its callers need. Only the length of
the main stack may change in the engine. -/
structure HandlerKept (live : Word → Prop) (old vm : Word) (m heap : Memory) : Prop where
  /-- The frames of the callers. -/
  frames : ∀ off n : Nat, 32 ≤ off → off + n ≤ 440 →
    readLE heap (child old + word off) n = readLE m (child old + word off) n
  /-- The engine. -/
  engine : ∀ off n : Nat, off + n ≤ 440 → off + n ≤ 296 ∨ 304 ≤ off →
    readLE heap (vm + word off) n = readLE m (vm + word off) n
  /-- The live bytes. -/
  live : Preserved live old 296 m heap

end BtcLean.Impl.ISA.X86.Execute
