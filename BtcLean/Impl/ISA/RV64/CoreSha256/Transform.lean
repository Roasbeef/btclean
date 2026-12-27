import BtcLean.Impl.ISA.RV64.CoreSha256.TransformCode
import BtcLean.Impl.ISA.RV64.Reflect.Generate
import BtcLean.Impl.ISA.Reflect.Named
import BtcLean.Impl.ISA.Reflect.Sha256

/-!
  # A checked run of Core's SHA-256 block function on RV64
-/

namespace BtcLean.Impl.ISA.RV64.CoreSha256

open BtcLean.Impl.ISA.RV64.Reflect
open BtcLean.Impl.ISA.Reflect hiding Expr
open BtcLean.Impl.ISA.Reflect (Expr)

/-- The memory of the function: its frame, the chaining words, one block of the
message, the pointer to the stack guard and the guard. -/
def transformShapes : List Shape := [
  ⟨1, 0, 640, 8, true⟩, ⟨2, 0, 32, 8, true⟩, ⟨3, 0, 64, 1, false⟩, ⟨0, 0xd04a98, 8, 8, false⟩,
  ⟨5, 0, 8, 8, false⟩]

/-- The PLT entry of `__bswapsi2`. -/
def reverseEntry : Nat := 0x60220

/-- The state at the entry. Names 1 to 8 are the chaining words, and names 9 to 24 are the
words of the message. -/
def transformStart : Snapshot where
  pc := 0x661b2c
  regs := (List.range 32).map fun i => match i with
    | 0 => .addr 0 0
    | 2 => .addr 1 640
    | 10 => .addr 2 0
    | 11 => .addr 3 0
    | 12 => .addr 4 0
    | i => .addr (100 + i) 0
  cells := [List.replicate 80 (.whole .top),
    pairs .name 1 4, pairs .reversed 9 8, [.whole (.addr 5 0)], [.whole (.addr 6 0)]]

/-- The chaining words. -/
def stateWords : List Expr := names 1 8

/-- The words of the message. -/
def blockWords : List Expr := names 9 16

/-- Keep the given registers. -/
def keepRegs (kept : List Nat) (l : List Value) : List Value :=
  (List.range 32).map fun i => if kept.contains i then nth .top i l else .top

/-- The state at the head of the loop. The other registers have no use there. -/
def atHead (s : Snapshot) : Snapshot := { s with regs := keepRegs [0, 2, 3, 4, 27] s.regs }

/-- The state after the loop. The frame has the saved registers and the address of the guard. -/
def atExit (s : Snapshot) : Snapshot where
  pc := 0x6655d8
  regs := keepRegs [0, 2, 3, 4] s.regs
  cells := [(List.replicate 65 (.whole .top)) ++ (nth [] 0 s.cells).drop 65,
    nth [] 1 transformStart.cells, [], nth [] 3 s.cells, nth [] 4 s.cells]

/-- The phases of the function. -/
def transformPhases : List Phase := [
  .run `entry 22,
  .goto `first (fun s => { s with pc := 0x661b82 }),
  .run `head 118,
  .goto `loop atHead,
  .run `last 3969,
  .also `news (Sha256.compressRun · stateWords blockWords),
  .goto `back (fun s => { s with pc := 0x6655d4 }),
  .run `again 1,
  .goto `leave atExit,
  .run `compared 6,
  .goto `restore (fun s => { s with pc := 0x6655ec }),
  .run `restored 14]

reflect_run transformCode transformShapes reverseEntry 25 transformStart transformPhases

end BtcLean.Impl.ISA.RV64.CoreSha256
