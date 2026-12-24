import BtcLean.Impl.ISA.RV64.CoreGrowEnter
import BtcLean.Impl.ISA.X86.Slots

/-!
  # The live registers of prevector::insert on RV64

  The function keeps its arguments in callee-saved registers. Both ways to
  find room for the new byte meet at +58.

  Checked claims:
  * The object, the position, the source address and the place of the new
    byte are live.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open StackBlock (spots)
open X86 (Slots)

/-- The linked address of prevector::insert. -/
abbrev insert : Word := coreRV64PrevectorInsertBase

/-- The capacity requested for `n` bytes. -/
def slack (n : Nat) : Nat := n / 2 + n

/-- The words that the epilogue reads. -/
def insertSaved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(8, guard), (16, g 20), (24, g 19), (32, g 18), (40, g 9), (48, g 8), (56, back)]

/-- The callee-saved registers in the body: the object, the position, the
address of the new byte's place, its source and the address of the guard. -/
def insertLive (g : Nat → Word) (obj src cell place : Word) (n : Nat) : Nat → Word
  | 8 => obj
  | 9 => word n
  | 18 => place
  | 19 => src
  | 20 => cell
  | j => g j

/-- The state at +58. -/
structure InsertReady (m : Memory) (g : Nat → Word) (sp cell guard back obj data src : Word)
    (n : Nat) (t : State) : Prop where
  /-- The program counter. -/
  pc : t.pc = insert + 58
  /-- The stack pointer. -/
  top : t.regs 2 = sp
  /-- The live registers. -/
  live : ∀ j ∈ saved, t.regs j = insertLive g obj src cell (data + word n) n j
  /-- A5: the length. -/
  length : t.regs 15 = word n
  /-- The written slots. -/
  keep : Changes (spots sp [(8, 56)]) m t.mem
  /-- The saved words. -/
  saved : Slots t.mem sp (insertSaved g guard back)

end BtcLean.Impl.ISA.RV64.CoreSpend
