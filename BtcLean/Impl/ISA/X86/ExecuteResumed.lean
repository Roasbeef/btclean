import BtcLean.Impl.ISA.X86.ExecuteCountedFields

/-!
  # The callers of an opcode method when it has returned on x86-64

  Checked claims:
  * The bytes that the opcode keeps contain all saved links of its callers.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

/-- What the opcode keeps for its callers: the frames above its own, the engine
except for the header of the main stack, and the live bytes. -/
def CallersKept (live : Word → Prop) (old vm : Word) (m heap : Memory) : Prop :=
  (∀ off n : Nat, 32 ≤ off → off + n ≤ 440 →
    readLE heap (child old + word off) n = readLE m (child old + word off) n) ∧
  (∀ off n : Nat, off + n ≤ 440 → off + n ≤ 288 ∨ 312 ≤ off →
    readLE heap (vm + word off) n = readLE m (vm + word off) n) ∧
  Preserved live old 296 m heap

/-- The state of the callers and of the engine behind an opcode of the script.
The memory `start` is the one at the entry of Step. -/
structure Resumed (live : Word → Prop) (m : Memory) (old vm bp ra index : Word)
    (len pos : Nat) (ordinal : Word) (start heap : Memory) : Prop where
  /-- Both links below Step and their frame pointers. -/
  links : readLE heap (child old + 32) 8 = child old + 112 ∧
    readLE heap (child old + 40) 8 = btcdAMD64ExecuteOpcodeBase + 624 ∧
    readLE heap (child old + 112) 8 = child old + 368 ∧
    readLE heap (child old + 120) 8 = btcdAMD64EngineStepBase + 331
  /-- The saved links of Step and of the loop. -/
  saved : SavedCalls heap (child old) vm bp ra
  /-- The engine still selects the same script. -/
  context : PushContext heap vm index
  /-- The flags, P2SH marker and witness pointer are unchanged. -/
  control : PushControl vm start heap
  /-- The tokenizer has no error. -/
  clear : readLE heap (vm + 248) 8 = 0
  /-- The cursor is behind the opcode. -/
  cursor : readLE heap (vm + 204) 4 = word pos
  /-- The length of the script. -/
  size : readLE heap (vm + 184) 8 = word len
  /-- Step has yet to advance the index of the opcode. -/
  position : readLE heap (vm + 160) 8 = ordinal
  /-- The live bytes. -/
  kept : Preserved live old 296 m heap

end BtcLean.Impl.ISA.X86.Execute
