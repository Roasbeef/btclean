import BtcLean.Impl.ISA.X86.EngineAdvance

/-!
  # The item on top of btcd's main stack on x86-64

  The item may be a slice of the script or an object that an opcode allocated.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.X86.NewEngine

/-- The bytes of the item can be read. They lie outside the frames of the
engine and outside the engine, and the runtime keeps them. -/
structure TopItem (p : Permissions) (protect : Word → Prop) (old vm buf : Word)
    (item : List UInt8) (heap : Memory) : Prop where
  /-- The memory holds the bytes. -/
  bytes : ∀ j (hj : j < item.length), heap (buf + word j) = item[j].toBitVec
  /-- The item obeys the element limit. -/
  small : item.length ≤ 520
  /-- The bytes can be read. -/
  read : UserSpan p.readable buf item.length
  /-- The frames of the loop, of Step and of their callees lie elsewhere. -/
  stack : DisjointRead (child old) 440 buf item.length
  /-- The engine lies elsewhere. -/
  engine : DisjointRead vm 440 buf item.length
  /-- The runtime keeps the bytes. -/
  held : Span protect buf item.length

end BtcLean.Impl.ISA.X86.Execute
