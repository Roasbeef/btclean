import BtcLean.Impl.ISA.RV64.Chain.ReadToken.Site

/-!
  # The places of a walk over a script

  The caller of `GetScriptOp` has the cursor, the opcode and the vector in its
  own frame. The callee uses the stack below the frame.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The arguments of the reader lie in the stack `S` of the caller. -/
structure TokenPlaces (p : Permissions) (S : Word × Nat) (r : Nat → Word) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the reader. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4208#64, 4208)
  /-- The cursor. -/
  cursor : Owned p.readable p.writable 8 (r 10, 8)
  /-- The place for the opcode. -/
  opcode : Owned p.readable p.writable 4 (r 12, 4)
  /-- The vector. -/
  object : Owned p.readable p.writable 8 (r 13, 24)
  /-- The stack is a part of the caller's stack. -/
  stackPart : Part (r 2 - 4208#64, 4208) S
  /-- So is the cursor. -/
  cursorPart : Part (r 10, 8) S
  /-- So is the opcode. -/
  opcodePart : Part (r 12, 4) S
  /-- So is the vector. -/
  objectPart : Part (r 13, 24) S
  /-- The stack is apart from the cursor. -/
  offCursor : Apart (r 2 - 4208#64, 4208) (r 10, 8)
  /-- It is apart from the opcode. -/
  offOpcode : Apart (r 2 - 4208#64, 4208) (r 12, 4)
  /-- It is apart from the vector. -/
  offObject : Apart (r 2 - 4208#64, 4208) (r 13, 24)
  /-- The three places are apart from each other. -/
  one : Apart (r 10, 8) (r 12, 4)
  /-- See above. -/
  two : Apart (r 10, 8) (r 13, 24)
  /-- See above. -/
  three : Apart (r 12, 4) (r 13, 24)

end BtcLean.Impl.ISA.RV64.Chain
