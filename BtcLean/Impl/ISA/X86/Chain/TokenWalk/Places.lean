import BtcLean.Impl.ISA.X86.Chain.ReadToken.Site

/-!
  # The places of a walk over a script on x86-64

  The caller of `GetScriptOp` has the cursor, the opcode and the vector in its
  own frame. The callee uses the stack below the frame.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The arguments of the reader lie in the stack `S` of the caller. -/
structure TokenPlaces (p : Permissions) (S : Word × Nat) (r : Nat → Word) : Prop where
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack of the reader. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 4200#64, 4200)
  /-- The return address. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The cursor. -/
  cursor : Owned (reads p) (writes p) 8 (r 7, 8)
  /-- The place for the opcode. -/
  opcode : Owned (reads p) (writes p) 4 (r 2, 4)
  /-- The vector. -/
  object : Owned (reads p) (writes p) 8 (r 1, 24)
  /-- The stack is a part of the caller's stack. -/
  stackPart : Part (r 4 - 4200#64, 4208) S
  /-- So is the cursor. -/
  cursorPart : Part (r 7, 8) S
  /-- So is the opcode. -/
  opcodePart : Part (r 2, 4) S
  /-- So is the vector. -/
  objectPart : Part (r 1, 24) S
  /-- The stack is apart from the cursor. -/
  offCursor : Apart (r 4 - 4200#64, 4208) (r 7, 8)
  /-- It is apart from the opcode. -/
  offOpcode : Apart (r 4 - 4200#64, 4208) (r 2, 4)
  /-- It is apart from the vector. -/
  offObject : Apart (r 4 - 4200#64, 4208) (r 1, 24)
  /-- The three places are apart from each other. -/
  one : Apart (r 7, 8) (r 2, 4)
  /-- See above. -/
  two : Apart (r 7, 8) (r 1, 24)
  /-- See above. -/
  three : Apart (r 2, 4) (r 1, 24)

end BtcLean.Impl.ISA.X86.Chain
