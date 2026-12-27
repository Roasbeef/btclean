import BtcLean.Impl.ISA.Core.ShortHash
import BtcLean.Impl.ISA.RV64.Reflect.Phase
import BtcLean.Impl.ISA.Reflect.Five
import BtcLean.Impl.ISA.Reflect.Ripemd160
import BtcLean.Impl.ISA.Reflect.Sha1

/-!
  # The block functions of SHA-1 and RIPEMD-160 on RV64

  Both functions compress one block of 64 bytes into five chaining words. They
  have no loop, and they check a stack guard before the return. So one
  description of the start and one list of phases cover both.
-/

namespace BtcLean.Impl.ISA.RV64.CoreShortHash

open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.RV64.Reflect
open BtcLean.Impl.ISA.Reflect

/-- The expression for a named word of the message as a load returns it. -/
def loadExpr : ShortHash → Nat → Expr
  | .ripemd160 => .name
  | .sha1 => .reversed

/-- The compression function on expressions. -/
def compressRun : ShortHash → Table → List Expr → List Expr → Result (List Expr)
  | .ripemd160 => Reflect.Ripemd160.compressRun
  | .sha1 => Reflect.Sha1.compressRun

/-- The memory of a block function with a frame of `n` bytes: the frame, the chaining words,
the block, the pointer to the stack guard and the guard. -/
def blockShapes (n : Nat) : List Shape := [
  ⟨1, 0, n, 8, true⟩, ⟨2, 0, 20, 8, true⟩, ⟨3, 0, 64, 1, false⟩, ⟨0, 0xd04a98, 8, 8, false⟩,
  ⟨5, 0, 8, 8, false⟩]

/-- The PLT entry of `__bswapsi2`. -/
def reverseEntry : Nat := 0x60220

/-- The state at the entry. Names 1 to 5 are the chaining words, and names 6 to 21 are the
words of the block. -/
def blockStart (h : ShortHash) (pc n : Nat) : Snapshot where
  pc := pc
  regs := (List.range 32).map fun i => match i with
    | 0 => .addr 0 0
    | 2 => .addr 1 n
    | 10 => .addr 2 0
    | 11 => .addr 3 0
    | i => .addr (100 + i) 0
  cells := [List.replicate (n / 8) (.whole .top), five .name 1, pairs (loadExpr h) 6 8,
    [.whole (.addr 5 0)], [.whole (.addr 6 0)]]

/-- The chaining words. -/
def stateWords : List Expr := names 1 5

/-- The words of the block. -/
def blockWords : List Expr := names 6 16

/-- The phases of a block function. The first `count` instructions lead to the check of the
stack guard. The epilogue starts at `next`. -/
def blockPhases (h : ShortHash) (count next : Nat) : List Phase := [
  .run `body count,
  .also `news (compressRun h · stateWords blockWords),
  .goto `restore (fun s => { s with pc := next }),
  .run `restored 14]

/-- The compression function on expressions describes the one on words. -/
theorem compress_run {h : ShortHash} {t : Table} {A : Assignment} {state block : Array UInt32}
    {s b r : List Expr} (ready : t.Ready) (hs : Words t A state s) (hb : Words t A block b)
    (run : compressRun h t s b = .ok r) : Words t A (h.compress state block) r := by
  cases h
  · exact Reflect.Ripemd160.compress_run ready hs hb run
  · exact Reflect.Sha1.compress_run ready hs hb run

end BtcLean.Impl.ISA.RV64.CoreShortHash
