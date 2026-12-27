import BtcLean.Impl.ISA.Reflect.Named
import BtcLean.Impl.ISA.Reflect.Sha256
import BtcLean.Impl.ISA.X86.CoreSha256.TransformCode
import BtcLean.Impl.ISA.X86.Reflect.Command

/-!
  # A checked run of Core's SHA-256 block function on x86-64

  Name 1 to 8 are the chaining words, and names 9 to 24 are the words of the
  message. Base 2 is the lowest address of the frame, base 3 the address of the
  chaining words, base 4 the address of the block and base 5 the number of the
  remaining blocks. Base 6 is the stack guard and base 7 the return address.
-/

namespace BtcLean.Impl.ISA.X86.CoreSha256

open BtcLean.Impl.ISA.X86.Reflect
open BtcLean.Impl.ISA.Reflect hiding Expr
open BtcLean.Impl.ISA.Reflect (Expr)

/-- The memory of the function: its frame, the return address, the chaining words, one block
of the message and the stack guard. -/
def transformShapes : List Shape := [
  ⟨2, 0, 200, 1, true⟩, ⟨2, 200, 8, 1, false⟩, ⟨3, 0, 32, 1, true⟩, ⟨4, 0, 64, 1, false⟩,
  ⟨1, 0x28, 8, 1, false⟩]

/-- The state at the entry. -/
def transformStart : Snapshot where
  pc := transformCode.base
  regs := (List.range 49).map fun i => match i with
    | 2 => .whole (.addr 5 0)
    | 4 => .whole (.addr 2 200)
    | 6 => .whole (.addr 4 0)
    | 7 => .whole (.addr 3 0)
    | i => .whole (.addr (100 + i) 0)
  flags := .none
  cells := [List.replicate 25 (.whole .top), [.whole (.addr 7 0)], pairs .name 1 4,
    pairs .reversed 9 8, [.whole (.addr 6 0)]]

/-- The chaining words. -/
def stateWords : List Expr := names 1 8

/-- The words of the message. -/
def blockWords : List Expr := names 9 16

/-- Keep the stack pointer and the direction flag. -/
def keepRegs (l : List Cell) : List Cell :=
  (List.range 49).map fun i => if i.beq 4 || i.beq 48 then nth Cells.unknown i l else .whole .top

/-- The state at the head of the loop. The other registers have no use there. -/
def atHead (s : Snapshot) : Snapshot := { s with regs := keepRegs s.regs, flags := .none }

/-- The state after the loop. The frame has the saved registers and the stack guard. -/
def atExit (s : Snapshot) : Snapshot where
  pc := 0x845186
  regs := keepRegs s.regs
  flags := .none
  cells := [(List.replicate 17 (.whole .top)) ++ (nth [] 0 s.cells).drop 17, nth [] 1 s.cells,
    nth [] 2 transformStart.cells, [], nth [] 4 s.cells]

/-- The stages of the function. -/
def transformStages : List (Stage Snapshot) := [
  .run `entry 15,
  .goto `first (fun s => { s with pc := 0x842804, flags := .none }),
  .run `head 17,
  .goto `loop atHead,
  .run `last 3350,
  .also `news (Sha256.compressRun · stateWords blockWords),
  .goto `leave atExit,
  .run `done 10]

reflect_amd64 transformCode transformShapes 25 transformStart transformStages

end BtcLean.Impl.ISA.X86.CoreSha256
