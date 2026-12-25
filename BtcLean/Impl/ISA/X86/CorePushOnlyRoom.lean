import BtcLean.Impl.ISA.Ranges
import BtcLean.Impl.ISA.X86.StackRoom

/-!
  # The memory ranges of Core's IsPushOnly on x86-64

  The function and the reader that it calls need 4096 bytes of stack. The
  script and the stack guard lie elsewhere.

  Checked claims:
  * The record names every range that a call uses.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The ranges that the function uses. -/
structure PushRoom (p : Permissions) (fs sp back obj data : Word) (n : Nat) : Prop where
  /-- The stack. -/
  room : StackRoom p 4032 64 0 sp
  /-- The caller is a user program. -/
  user : back.toNat < 2 ^ 47
  /-- The guard can be read. -/
  tls : UserSpan p.readable (fs + 40#64) 8
  /-- The guard is not on the stack. -/
  away : Apart (sp - BitVec.ofNat 64 4032, 4096) (fs + 40#64, 8)
  /-- The script object is not on the stack. -/
  object : Apart (sp - BitVec.ofNat 64 4032, 4096) (obj, 32)
  /-- The script bytes are not on the stack. -/
  bytes : Apart (sp - BitVec.ofNat 64 4032, 4096) (data, n)

end BtcLean.Impl.ISA.X86.ScriptHash
