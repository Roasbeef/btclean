import BtcLean.Impl.ISA.X86.ExecutePushReady

/-!
  # Step has run one opcode on x86-64

  Step asks for the outcome of an opcode at one point. This record states what
  is known there after a nil outcome, for every script, depth and count.
  It contains no theorem.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

/-- Step has run the opcode with the index `ordinal`. The cursor is at `pos`,
behind the opcode, and the stack has `d` items. -/
structure Stepped (live : Word → Prop) (m : Memory) (old fs vm main bp ra g data index : Word)
    (bytes : List UInt8) (pos cap d : Nat) (ordinal count : Word) (t : State) : Prop where
  /-- Step reads the outcome, which is nil. -/
  entry : t.pc = btcdAMD64EngineStepBase + 331 ∧ t.regs 4 = child old + 128 ∧ t.regs 14 = g ∧
    t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.regs 0 = 0
  /-- The saved links of Step, the loop and Execute. -/
  saved : SavedCalls t.mem (child old) vm bp ra
  /-- Step keeps the address of the tokenizer in its frame. -/
  receiver : readLE t.mem (child old + 360) 8 = vm + 176
  /-- The live bytes keep their values. -/
  kept : Preserved live old 296 m t.mem
  /-- The engine still selects the same script. -/
  context : PushContext t.mem vm index
  /-- The header of the main stack. -/
  header : SliceAt t.mem (vm + 288) main (word d) (word 1003)
  /-- The tokenizer is behind the opcode and has no error. -/
  input : Input t.mem (vm + 176) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
    btcdAMD64Barrier bytes pos cap
  /-- The data word of the tokenizer's error is zero. -/
  err : readLE t.mem (vm + 256) 8 = 0
  /-- Step has yet to advance the index of the opcode. -/
  position : readLE t.mem (vm + 160) 8 = ordinal
  /-- The tokenizer names the same opcode. -/
  current : (readLE t.mem (vm + 208) 4).truncate 32 = ordinal.truncate 32
  /-- The number of counted operations. -/
  charged : readLE t.mem (vm + 376) 8 = count

end BtcLean.Impl.ISA.X86.Execute
