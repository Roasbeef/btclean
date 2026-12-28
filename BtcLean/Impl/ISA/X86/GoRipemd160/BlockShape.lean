import BtcLean.Impl.ISA.RV64.GoRipemd160.BlockRun
import BtcLean.Impl.ISA.X86.GoRipemd160.BlockCode
import BtcLean.Impl.ISA.X86.Reflect.Snapshot

/-!
  # The rounds of btcd's RIPEMD-160 block function on x86-64

  Before the rounds the function has copied the words of the block to its
  frame. The rounds of each block are loops with a counter, so the kernel
  follows them. They read the order of the words and the rotations from four
  tables. The checked run ends after the function stores the new chaining
  words.
-/

namespace BtcLean.Impl.ISA.X86.GoRipemd160

open BtcLean.Impl.ISA.RV64.GoRipemd160 (tableEntries)
open BtcLean.Impl.ISA.X86.Reflect
open BtcLean.Impl.ISA.Reflect

/-- The address of the first of the four tables. -/
def tablesBase : Nat := 0xf69b00

/-- The memory of one pass: the words of the block, the other slots of the frame, the saved
address of the chaining words, the chaining words and the tables. -/
def blockShapes : List Shape := [
  ⟨2, 4, 64, 1, false⟩, ⟨2, 0x44, 4, 1, true⟩, ⟨2, 0x48, 0x40, 1, true⟩, ⟨2, 0x98, 8, 1, false⟩,
  ⟨3, 0, 20, 1, true⟩, ⟨0, tablesBase, 2560, 1, false⟩]

/-- The registers before the rounds of a block. The chaining words have the names 1 to 5. RAX
has their address, which is base 3, and RSP has the address of the frame, which is base 2. The
other registers have their own values. -/
def startReg (i : Nat) : Cell := match i with
  | 0 => .whole (.addr 3 0)
  | 4 => .whole (.addr 2 0)
  | 6 => .whole (.word .loose (.name 1))
  | 8 => .whole (.word .loose (.name 2))
  | 9 => .whole (.word .loose (.name 3))
  | 10 => .whole (.word .loose (.name 4))
  | 11 => .whole (.word .loose (.name 5))
  | i => .whole (.addr (100 + i) 0)

/-- The state before the rounds of a block. Names 6 to 21 are the words of the block. -/
def blockStart : Snapshot where
  pc := 0x777c65
  regs := (List.range 49).map startReg
  flags := .none
  cells := [pairs .name 6 8, [.whole .top], List.replicate 8 (.whole .top), [.whole (.addr 3 0)],
    five .name 1, tableEntries.map fun k => .whole (.addr 0 k)]

end BtcLean.Impl.ISA.X86.GoRipemd160
