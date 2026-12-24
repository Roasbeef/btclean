import BtcLean.Impl.ISA.RV64.GoEnter

/-!
  # The addresses of one wire writer call on RV64

  btcd's wire writers pass the same values down to every nested call: the
  goroutine, the two words of the io.Writer and a buffer of eight bytes. Only
  the stack pointer moves.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The addresses that one call works with, and its fixed inputs. -/
structure Spot where
  /-- The stack pointer. -/
  sp : Word
  /-- The number of free stack bytes below it. -/
  depth : Nat
  /-- The goroutine. -/
  g : Word
  /-- The method table of the writer. -/
  tab : Word
  /-- The SHA-256 digest behind the writer. -/
  d : Word
  /-- The buffer. -/
  b : Word
  /-- The bytes that the call only reads. -/
  I : Word → Prop
  /-- A memory that holds the first values of the inputs. -/
  start : Memory

/-- The stack area with some bytes above the stack pointer. -/
def Spot.area (S : Spot) (top : Nat) : StackArea := ⟨S.sp, S.depth, top⟩

/-- The addresses seen from a frame of `k` bytes. -/
def Spot.push (S : Spot) (k : Nat) : Spot := { S with sp := S.sp - word k, depth := S.depth - k }

/-- What a routine with a frame of `k` bytes writes on the stack: its frame,
and `n` spill bytes above the link of its caller. -/
def zone (sp : Word) (k n : Nat) : List (Word × Nat) := [(sp, k), (sp + word (k + 8), n)]

/-- What a call writes: the digest, the buffer and `n` spill bytes. -/
def Spot.marks (S : Spot) (n : Nat) : List (Word × Nat) :=
  [(S.d, 120), (S.b, 8), (S.sp + 8, n)]

end BtcLean.Impl.ISA.RV64.Wire
