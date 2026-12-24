import BtcLean.Impl.ISA.RV64.ExecuteWorldMoves
import BtcLean.Impl.ISA.RV64.ScriptHashInstall
import BtcLean.Impl.ISA.RV64.ScriptHashTools

/-!
  # The loop at the locking script of a P2SH spend on RV64

  Checked claims:
  * This module states what holds when the loop calls Step for the first opcode
    of the locking script. The stack was saved in a new array.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine

/-- The state `u` at the first opcode of the locking script. The memory `heap`
is the one after the runtime call, and `q` is the array of saved headers. -/
structure Locked (p : Permissions) (H : GoHeap) (I : Word → Prop) (m heap : Memory)
    (old g vm pair main ra data cap q : Word) (bytes : List UInt8) (depth d : Nat) (u : State) :
    Prop where
  /-- The premises of the loop, with the saved headers as a fixed input. -/
  world : World p H (fun x => I x ∨ Inner q (24 * d) x) heap old g vm pair main depth
  /-- The loop calls Step. -/
  ready : PushReady (fun x => (I x ∨ Inner q (24 * d) x) ∨ H.records x) heap old vm main ra g data 1
    bytes 0 cap.toNat d 0 0 u
  /-- The cost of the array. -/
  grown : H.Grown (H.charge (24 * d)) m heap
  /-- The inputs are unchanged. -/
  frame : GoFrame p H ⟨base old, depth, 392⟩ g I m heap
  /-- The array can be read and is aligned. -/
  read : Span p.readable q (24 * d) ∧ q.toNat % 8 = 0
  /-- It holds the headers of the stack. -/
  copied : ∀ j, j < d → ∀ x ∈ [(0 : Word), 8, 16],
    readLE heap (q + word (24 * j) + x) 8 = readLE m (main + word (24 * j) + x) 8
  /-- The engine has the saved slice. -/
  saved : readLE u.mem (vm + 264) 8 = q ∧ readLE u.mem (vm + 272) 8 = word d ∧
    readLE u.mem (vm + 280) 8 = word d
  /-- The fields that belong to neither the counters, the tokenizer nor the saved
  slice are unchanged. -/
  fields : ∀ off k, off + k ≤ 440 → off + k ≤ 152 ∨ 288 ≤ off → off + k ≤ 376 ∨ 384 ≤ off →
    readLE u.mem (vm + word off) k = readLE m (vm + word off) k
  /-- The stack is unchanged. -/
  slots : PriorSlots main d m u.mem

end BtcLean.Impl.ISA.RV64.ScriptHash
