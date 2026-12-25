import BtcLean.Impl.ISA.HashSlice

/-!
  # The state of btcd's engine during a tapscript

  Before the engine executes a leaf script it stores the witness program and a
  context for the script path. The signature opcodes read these fields to
  select the rules of BIP342. The layout is the same on both architectures.

  Checked claims:
  * The predicate names the fields that select tapscript, and says that they are
    readable.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span)

/-- The engine at `vm` executes a tapscript. The word `x` points to the context
of the script path. -/
structure Tapscript (P : Word → Prop) (m : Memory) (vm x : Word) : Prop where
  /-- The version and the first word of the witness program. -/
  program : Span P (vm + 384) 16
  /-- The version is not zero. -/
  version : readLE m (vm + 384) 8 ≠ 0
  /-- There is a witness program. -/
  witness : readLE m (vm + 392) 8 ≠ 0
  /-- The place of the context. -/
  place : Span P (vm + 424) 8
  /-- The context. -/
  context : readLE m (vm + 424) 8 = x
  /-- There is a context. -/
  some : x ≠ 0

end BtcLean.Impl.ISA.Taproot
