import BtcLean.Impl.ISA.Core.ShortHash
import BtcLean.Impl.ISA.Reflect.Five
import BtcLean.Impl.ISA.Reflect.Ripemd160
import BtcLean.Impl.ISA.Reflect.Sha1
import BtcLean.Impl.ISA.Reflect.Stage
import BtcLean.Impl.ISA.X86.Reflect.Snapshot

/-!
  # The block functions of SHA-1 and RIPEMD-160 on x86-64

  Both functions compress one block of 64 bytes into five chaining words. They
  have no loop, and both use 152 bytes of the stack. So one description of the
  start covers both.

  The function reads the guard of the stack from the thread data twice. The
  guard is the same, so the test at the end succeeds.
-/

namespace BtcLean.Impl.ISA.X86.CoreShortHash

open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.X86.Reflect
open BtcLean.Impl.ISA.Reflect

/-- The expression for a named word of the message as a load returns it. -/
def loadExpr : ShortHash → Nat → Expr
  | .ripemd160 => .name
  | .sha1 => .reversed

/-- The compression function on expressions. -/
def compressRun : ShortHash → Table → List Expr → List Expr → Result (List Expr)
  | .ripemd160 => Reflect.Ripemd160.compressRun
  | .sha1 => Reflect.Sha1.compressRun

/-- The memory of a block function: the frame, the return address, the chaining words, the
block and the stack guard. -/
def blockShapes : List Shape := [
  ⟨2, 0, 152, 1, true⟩, ⟨2, 152, 8, 1, false⟩, ⟨3, 0, 20, 1, true⟩, ⟨4, 0, 64, 1, false⟩,
  ⟨1, 0x28, 8, 1, false⟩]

/-- The state at the entry. Names 1 to 5 are the chaining words, and names 6 to 21 are the
words of the block. Base 5 is the stack guard, and base 6 is the return address. -/
def blockStart (h : ShortHash) (pc : Nat) : Snapshot where
  pc := pc
  regs := (List.range 49).map fun i => match i with
    | 4 => .whole (.addr 2 152)
    | 6 => .whole (.addr 4 0)
    | 7 => .whole (.addr 3 0)
    | i => .whole (.addr (100 + i) 0)
  flags := .none
  cells := [List.replicate 19 (.whole .top), [.whole (.addr 6 0)], five .name 1,
    pairs (loadExpr h) 6 8, [.whole (.addr 5 0)]]

/-- The chaining words. -/
def stateWords : List Expr := names 1 5

/-- The words of the block. -/
def blockWords : List Expr := names 6 16

/-- The stages of a block function. All instructions except the last one run in one
stretch. -/
def blockStages (h : ShortHash) (count : Nat) : List (Stage Snapshot) := [
  .run `last count,
  .also `news (compressRun h · stateWords blockWords)]

/-- The compression function on expressions describes the one on words. -/
theorem compress_run {h : ShortHash} {t : Table} {A : Assignment} {state block : Array UInt32}
    {s b r : List Expr} (ready : t.Ready) (hs : Words t A state s) (hb : Words t A block b)
    (run : compressRun h t s b = .ok r) : Words t A (h.compress state block) r := by
  cases h
  · exact Reflect.Ripemd160.compress_run ready hs hb run
  · exact Reflect.Sha1.compress_run ready hs hb run

end BtcLean.Impl.ISA.X86.CoreShortHash
