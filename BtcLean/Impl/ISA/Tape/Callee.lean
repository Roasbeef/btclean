import BtcLean.Impl.ISA.Reflect.Storage
import BtcLean.Impl.ISA.Tape.Object

/-!
  # Functions that the code calls

  A function gets the addresses of some objects and some words in registers. It writes its results
  to objects and perhaps to a register. It uses some bytes below the stack pointer.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Reflect (Assignment Shape)

/-- The words of some objects. The registers have their addresses. -/
def gathered (choose : Object → Bool) (r : Nat → Word) (m : Memory) (os : List Object) :
    List Word := os.flatMap fun o => match choose o with
  | true => o.wordsAt m (o.address r)
  | false => []

/-- The interface of a function. -/
structure Callee where
  /-- The address of its first instruction. -/
  entry : Nat
  /-- Its number among the called functions. -/
  number : Nat
  /-- The objects. -/
  objects : List Object
  /-- The registers with words as arguments. -/
  scalars : List Nat
  /-- Pairs of registers with the same contents. -/
  same : List (Nat × Nat) := []
  /-- Registers with a given value, such as a size that the function needs. -/
  fixed : List (Nat × Nat) := []
  /-- The number of the stack pointer. -/
  sp : Nat
  /-- The number of words below the stack pointer that the function uses. -/
  frame : Nat
  /-- The register of a result. -/
  result : Option Nat
  /-- The registers that keep their contents. -/
  kept : List Nat
  deriving Repr, Inhabited, Lean.ToExpr

namespace Callee

variable (c : Callee)

/-- The base addresses. After zero and the return address comes the end of the stack area. -/
def base (back : Word) (r : Nat → Word) : Nat → Word
  | 0 => 0
  | 1 => back
  | 2 => r c.sp - BitVec.ofNat 64 (8 * c.frame)
  | n + 3 => r n

/-- The base addresses, for the memory ranges of the function. -/
def place (back : Word) (r : Nat → Word) : Assignment := ⟨fun _ => 0, c.base back r, rfl⟩

/-- The memory range of an object. -/
def shape (o : Object) : Shape := ⟨o.reg + 3, o.offset, o.size, o.align, o.written⟩

/-- The memory range of the stack area. -/
def stack : Shape := ⟨2, 0, 8 * c.frame, 16, true⟩

/-- The memory ranges of the function. -/
def shapes : List Shape := c.stack :: c.objects.map shape

/-- The arguments. -/
def args (r : Nat → Word) (m : Memory) : List Word :=
  gathered (·.read) r m c.objects ++ c.scalars.map r

/-- The results. The addresses of the objects are the contents of the registers at the start. -/
def outs (r : Nat → Word) (m : Memory) (r' : Nat → Word) : List Word :=
  gathered (·.written) r m c.objects ++ (c.result.map r').toList

/-- Some registers have the same contents, and some have their given values. -/
def Same (r : Nat → Word) : Prop :=
  (∀ e ∈ c.same, r e.1 = r e.2) ∧ ∀ e ∈ c.fixed, r e.1 = BitVec.ofNat 64 e.2

end Callee

end BtcLean.Impl.ISA.Tape
