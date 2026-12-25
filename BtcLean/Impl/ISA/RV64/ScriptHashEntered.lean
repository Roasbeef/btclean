import BtcLean.Impl.ISA.RV64.ExecutePushItem
import BtcLean.Impl.ISA.RV64.ExecuteWorld
import BtcLean.Impl.ISA.RV64.ExecutePushReady
import BtcLean.Impl.ISA.RV64.ScriptHashSaveRun

/-!
  # Step at the first opcode of the redeem script on RV64

  This record describes the loop after a successful locking script. It contains
  no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine

/-- The state `u` at the first opcode of the redeem script. The memory `m` is
the one at the end of the locking script and `heap` the one after the last
runtime call. The `n` items are the saved ones from `q`. -/
structure Entered (p : Permissions) (H : GoHeap) (I : Word → Prop) (m heap : Memory)
    (old g vm arr main ra data cap q : Word) (bytes : List UInt8) (depth n : Nat) (u : State) :
    Prop where
  /-- The premises of the loop. The new script list is a further input. -/
  world : World p H (fun x => I x ∨ Inner arr 96 x) heap old g vm arr main depth
  /-- The loop calls Step. -/
  ready : PushReady (fun x => (I x ∨ Inner arr 96 x) ∨ H.records x) heap old vm main ra g data 2
    bytes 0 cap.toNat n
    0 0 u
  /-- The inputs are unchanged. -/
  frame : GoFrame p H ⟨base old, depth, 392⟩ g I m heap
  /-- An ignored error and the list came from the heap. -/
  grown : H.Grown (H.charge 24 + H.charge 96) m heap
  /-- The engine has three scripts in the new list, and no OP_CODESEPARATOR
  was run. -/
  scripts : readLE u.mem (vm + 128) 8 = arr ∧ readLE u.mem (vm + 136) 8 = 3 ∧
    readLE u.mem (vm + 168) 8 = 0
  /-- The list can be read, it is aligned, and its third entry is the redeem
  script. -/
  list : Span p.readable arr 96 ∧ arr.toNat % 8 = 0 ∧
    SliceAt heap (arr + 48) data (word bytes.length) cap
  /-- The items are the saved ones. -/
  items : ∀ j, j < n → ∀ x ∈ [(0 : Word), 8, 16],
    readLE u.mem (main + word (24 * j) + x) 8 = readLE m (q + word (24 * j) + x) 8
  /-- The fields that belong to neither the script list, the counters, the
  tokenizer nor the stack length are unchanged. -/
  fields : ∀ off k, off + k ≤ 440 → off + k ≤ 128 ∨ 264 ≤ off → off + k ≤ 296 ∨ 304 ≤ off →
    off + k ≤ 376 ∨ 384 ≤ off → readLE u.mem (vm + word off) k = readLE m (vm + word off) k

end BtcLean.Impl.ISA.RV64.ScriptHash
