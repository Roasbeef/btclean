import BtcLean.Impl.ISA.GoFrame
import BtcLean.Impl.ISA.SpendImages

/-!
  # Step after the parse check of the redeem script on RV64

  This record describes the state after checkScriptParses returned nil. It
  contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- Step popped the result of the locking script and `d` items remain. The
redeem script's slice is in the frame. The memory `m` is the one at the end of
the locking script. -/
structure Parsed (p : Permissions) (H : GoHeap) (a : StackArea) (g : Word) (I : Word → Prop)
    (vm data len cap : Word) (d : Nat) (m : Memory) (t : State) : Prop where
  /-- The extension of the script list follows. -/
  pc : t.pc = btcdRV64EngineStepBase + 480
  /-- The stack pointer. -/
  stack : t.regs 2 = a.sp
  /-- The goroutine. -/
  thread : t.regs 27 = g
  /-- The parser returned nil. -/
  nil : t.regs 10 = 0
  /-- The inputs and the frame. -/
  frame : GoFrame p H a g I m t.mem
  /-- Nothing was taken from the heap. -/
  grown : H.Grown 0 m t.mem
  /-- Only the stack area and the engine changed. -/
  byte : ∀ x, a.Off x → 440 ≤ (x - vm).toNat → t.mem x = m x
  /-- The script index is two. -/
  index : readLE t.mem (vm + 152) 8 = 2
  /-- The stack has one item less. -/
  size : readLE t.mem (vm + 296) 8 = word d
  /-- The opcode index and the operation count are reset. -/
  counters : readLE t.mem (vm + 160) 8 = 0 ∧ readLE t.mem (vm + 376) 8 = 0
  /-- The other engine fields are unchanged. -/
  other : ∀ off k, off + k ≤ 440 → (off + k ≤ 152 ∨ 168 ≤ off) → (off + k ≤ 296 ∨ 304 ≤ off) →
    (off + k ≤ 376 ∨ 384 ≤ off) → readLE t.mem (vm + word off) k = readLE m (vm + word off) k
  /-- The slice of the redeem script. -/
  redeem : readLE t.mem (a.sp + 216) 8 = data ∧ readLE t.mem (a.sp + 96) 8 = len ∧
    readLE t.mem (a.sp + 112) 8 = cap
  /-- The return address of Step is unchanged. -/
  link : readLE t.mem a.sp 8 = readLE m a.sp 8
  /-- The words above it are unchanged. -/
  slots : ∀ off, 224 ≤ off → off + 8 ≤ 296 →
    readLE t.mem (a.sp + word off) 8 = readLE m (a.sp + word off) 8

end BtcLean.Impl.ISA.RV64.ScriptHash
