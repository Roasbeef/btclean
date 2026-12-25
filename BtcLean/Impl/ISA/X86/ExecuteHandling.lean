import BtcLean.Impl.ISA.RV64.ExecuteEngineFields
import BtcLean.Impl.ISA.X86.ExecuteSaved
import BtcLean.Impl.ISA.X86.ExecuteStepped

/-!
  # The routine of an opcode has started on x86-64

  This record states what holds at the first instruction of the routine of a
  counted opcode, for every script, depth and count. It contains no theorem.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Execute (EngineKept)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

/-- The dispatcher has called the routine at `dest`. The stack has `d` items,
and `count` operations were counted before this one. The memory `before` is the
one at the entry of Step. -/
structure Handling (live : Word → Prop) (m : Memory) (old fs vm main bp ra g data index : Word)
    (bytes : List UInt8) (pos cap d count : Nat) (ordinal dest link : Word) (before : Memory)
    (v : State) : Prop where
  /-- The control state at the entry. The engine is the last argument. -/
  entry : v.pc = dest ∧ v.regs 4 = child old - 72 ∧ v.regs 14 = g ∧ v.fsBase = fs ∧
    v.regs 46 = 0 ∧ v.regs 47 = 0 ∧ v.regs 6 = vm
  /-- The first argument is the table entry of the opcode. -/
  record : v.regs 0 = record btcdAMD64OpcodesBase (bytes.getD pos 0)
  /-- The return address. -/
  link : readLE v.mem (child old - 72) 8 = link
  /-- The saved links of the dispatcher and of the opcode checks. -/
  links : readLE v.mem (child old + 32) 8 = child old + 112 ∧
    readLE v.mem (child old + 40) 8 = btcdAMD64ExecuteOpcodeBase + 624 ∧
    readLE v.mem (child old + 112) 8 = child old + 368 ∧
    readLE v.mem (child old + 120) 8 = btcdAMD64EngineStepBase + 331
  /-- The saved links of Step, the loop and Execute. -/
  saved : SavedCalls v.mem (child old) vm bp ra
  /-- Step keeps the address of the tokenizer in its frame. -/
  receiver : readLE v.mem (child old + 360) 8 = vm + 176
  /-- The live bytes keep their values. -/
  kept : Preserved live old 296 m v.mem
  /-- The engine still selects the same script. -/
  context : PushContext v.mem vm index
  /-- The header of the main stack. -/
  header : SliceAt v.mem (vm + 288) main (word d) (word 1003)
  /-- The tokenizer is behind the opcode and has no error. -/
  input : Input v.mem (vm + 176) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
    btcdAMD64Barrier bytes (pos + 1) cap
  /-- The data word of the tokenizer's error is zero. -/
  err : readLE v.mem (vm + 256) 8 = 0
  /-- Step has yet to advance the index of the opcode. -/
  position : readLE v.mem (vm + 160) 8 = ordinal
  /-- The tokenizer names the same opcode. -/
  current : (readLE v.mem (vm + 208) 4).truncate 32 = ordinal.truncate 32
  /-- The operation is counted. -/
  charged : readLE v.mem (vm + 376) 8 = word (count + 1)
  /-- The stack slots are the ones at the entry of Step. -/
  previous : ∀ off n : Nat, off + n ≤ 24 * d →
    readLE v.mem (main + word off) n = readLE before (main + word off) n
  /-- The other fields of the engine are the ones at the entry of Step. -/
  engine : EngineKept vm before v.mem

end BtcLean.Impl.ISA.X86.Execute
