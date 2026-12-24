import BtcLean.Impl.ISA.X86.CheckSigInsertLive

/-!
  # The common insertion of prevector::insert on x86-64

  Both forms of the object reach the same code at +59.

  Checked claims:
  * The record gives the registers, the changes and the saved words.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

/-- The state at +59. -/
structure InsertReady (p : Permissions) (m : Memory) (g : Nat → Word)
    (sp fs guard back obj data src : Word) (n : Nat) (t : State) : Prop where
  /-- The program counter. -/
  pc : t.pc = insert + 59
  /-- The stack pointer. -/
  top : t.regs 4 = sp
  /-- The thread base. -/
  tls : t.fsBase = fs
  /-- The saved arguments. -/
  live : InsertLive t.regs g obj src n
  /-- R13: the address of the new byte's place. -/
  place : t.regs 13 = data + word n
  /-- RDX: the length. -/
  length : t.regs 2 = word n
  /-- The written slots. -/
  keep : Changes (spots sp [(8, 48)]) m t.mem
  /-- The saved words. -/
  saved : Slots t.mem sp (insertSaved g guard back)

end BtcLean.Impl.ISA.X86.CheckSig
