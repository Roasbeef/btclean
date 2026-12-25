import BtcLean.Impl.ISA.HeapScriptSnoc
import BtcLean.Impl.ISA.X86.NestedFound

/-!
  # The copy of a redeem script on x86-64

  VerifyScript copies the redeem script into the block of a vector.

  Checked claims:
  * This module states a condition. It has no theorem.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked

/-- Between two steps of the copy. The redeem script is at `x`. -/
structure Copying (p : Permissions) (H : Heap (Data p)) (S : Word × Nat)
    (base start : Memory) (fs : Word) (R : VerifyCall) (mine : List (Word × Nat)) (k : Nat)
    (code program : List UInt8) (new out stop : Word) (cap : Nat) (rows : List StackRow)
    (out' : Word) (cap' : Nat) (rows' : List StackRow) (temp : List (Word × Nat)) (x : Word)
    (vals : List (Word × Nat × Word)) (pc : Word) (v : State) : Prop where
  /-- The registers. -/
  site : NestedSite fs R out stop out' pc v
  /-- The redeem script. -/
  redeem : ShaReply.argument v.mem x (word code.length) = code
  /-- The program. -/
  bytes : ShaReply.argument v.mem new (word program.length) = program
  /-- The storage and the variables. -/
  stage : VerifyStage H S base start R mine k v.mem vals out cap rows out' cap' rows' temp

end BtcLean.Impl.ISA.X86.ScriptHash
