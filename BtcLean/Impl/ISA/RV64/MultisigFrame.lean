import BtcLean.Impl.ISA.RV64.MultisigEnv

/-!
  # The limits of one call of btcd's RV64 opcodeCheckMultiSig

  These facts do not depend on the memory. The stack area covers the frame of
  the opcode and the frames of all callees.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.ISA.Multisig (Call)
open BtcLean.Impl.ISA.RV64.Digest (Service)

/-- The facts of one call that do not depend on the memory. A library call may
use `e` bytes of stack. -/
structure Frame (H : GoHeap) (S V : Service) (e : Nat) (a : StackArea) (c : Call)
    (cur : SigParse.Cursor) (script : List UInt8) : Prop where
  /-- The link is even. -/
  even : c.back &&& ~~~1 = c.back
  /-- The engine lies outside the stack area. -/
  engine : Span a.Off c.vm 440
  /-- The runtime keeps no record in the two words that the opcode writes. -/
  free : ∀ x, H.records x → Outside (gaps c.vm) x
  /-- The stack area covers every callee. -/
  deep : 424 + S.depth + V.depth ≤ a.depth ∧ e ≤ a.depth
  /-- The hash call covers the frames of its first steps. -/
  hash : 296 ≤ S.depth
  /-- The limits of the current script. -/
  fits : cur.Fits script
  /-- The script length is in the range of the byte routines. -/
  small : script.length < 2 ^ 31
  /-- The number of keys and the number of signatures. -/
  counts : c.keys.length ≤ 20 ∧ c.sigs.length ≤ c.keys.length
  /-- The limit of the operations of a script. -/
  ops : c.ops + c.keys.length ≤ 201
  /-- The operands are in the array of the main stack. -/
  height : c.below + c.items.length ≤ c.rows ∧ 1003 ≤ c.rows ∧ c.rows < 2 ^ 31

end BtcLean.Impl.ISA.RV64.Multisig
