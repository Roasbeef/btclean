import BtcLean.Impl.ISA.HeapScriptSnoc
import BtcLean.Impl.ISA.X86.NestedFound

/-!
  # The request for the copy of a redeem script on x86-64

  VerifyScript copies the redeem script into a vector. It first asks for a
  block of storage.

  Checked claims:
  * This module states a condition. It has no theorem.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked

/-- The variables before the block of the vector is there. -/
abbrev askedCells (R : VerifyCall) (dst keep : Word) (l : Nat) :
    List (Word × Nat × Word) :=
  [(8#64, 8, word l), (24#64, 8, dst + word l), (32#64, 8, dst), (0#64, 8, R.sp + 272#64),
    (300#64, 4, 0), (56#64, 8, keep)]

/-- The state at the call of operator new. -/
structure Asked (p : Permissions) (H : Heap (Data p)) (S : Word × Nat)
    (base start : Memory) (fs : Word) (R : VerifyCall) (mine : List (Word × Nat)) (k : Nat)
    (code program : List UInt8) (dst new : Word) (version : Nat) (keep out stop : Word)
    (cap : Nat) (rows : List StackRow) (out' : Word) (cap' : Nat) (rows' : List StackRow)
    (heap : Memory) (c : State) : Prop where
  /-- The call. -/
  call : Calling R.sp fs c.regs heap (HeapService.new).base (verifyEntry + 3107) c
  /-- The direction flag is clear. -/
  direction : c.directionFlag = false
  /-- The size. -/
  count : c.regs 7 = word code.length
  /-- The registers after it. -/
  after : ∀ v, CallSite R.sp fs c.regs (verifyEntry + 3107) v →
    NestedSite fs R out stop out' (verifyEntry + 3107) v
  /-- The redeem script. -/
  redeem : ShaReply.argument c.mem dst (word code.length) = code
  /-- The program. -/
  bytes : ShaReply.argument c.mem new (word program.length) = program
  /-- The storage and the variables. -/
  stage : VerifyStage H S base start R mine k c.mem (askedCells R dst keep code.length ++
    nestCells R dst code.length version new program.length out' cap') out cap rows out' cap' rows'
    ((new, program.length) :: heldBlocks dst code.length)

end BtcLean.Impl.ISA.X86.ScriptHash
