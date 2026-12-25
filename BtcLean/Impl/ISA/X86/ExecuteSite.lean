import BtcLean.Impl.ISA.X86.ExecuteWorld

/-!
  # The addresses of one run of Execute on x86-64

  Most statements about the loop share the same nine values. This module
  names them once. It contains no theorem.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The values that stay fixed during one run of Execute. -/
structure Site where
  /-- The caller's stack pointer minus 200, the base of NewEngine's frame. -/
  old : Word
  /-- The segment base. -/
  fs : Word
  /-- The goroutine. -/
  g : Word
  /-- The engine. -/
  vm : Word
  /-- The array of scripts that NewEngine made. -/
  pair : Word
  /-- The array of the main stack. -/
  main : Word
  /-- The frame pointer of the caller. -/
  bp : Word
  /-- The return address of Execute. -/
  ra : Word
  /-- The stack below the frame of Step. -/
  depth : Nat

end BtcLean.Impl.ISA.X86.Execute
