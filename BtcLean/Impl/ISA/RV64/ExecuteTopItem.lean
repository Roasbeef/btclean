import BtcLean.Impl.ISA.RV64.ExecutePushData

/-!
  # The item on top of btcd's main stack on RV64

  The item may be a slice of the script or an object that an opcode allocated.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The bytes of the item can be read. They lie outside the frames of the
engine and outside the engine, and the runtime keeps them. -/
structure TopItem (p : Permissions) (protect : Word → Prop) (old vm main : Word) (d : Nat)
    (buf cap : Word) (item : List UInt8) (heap : Memory) : Prop where
  /-- The slot after `d` items holds the slice. -/
  slice : SliceAt heap (StackPush.slot main d) buf (word item.length) cap
  /-- The memory holds the bytes. -/
  bytes : ∀ j (hj : j < item.length), heap (buf + word j) = item[j].toBitVec
  /-- The length is a valid Go length. -/
  small : item.length < 2 ^ 63
  /-- The bytes can be read. -/
  read : Span p.readable buf item.length
  /-- The frames of the loop, of Step and of their callees lie elsewhere. -/
  stack : DisjointRead (dispatchBase old) 472 buf item.length
  /-- The engine lies elsewhere. -/
  engine : DisjointRead vm 440 buf item.length
  /-- The runtime keeps the bytes and the slot. -/
  held : Span protect buf item.length ∧ Span protect (StackPush.slot main d) 24

end BtcLean.Impl.ISA.RV64.Execute
