import BtcLean.Impl.ISA.X86.LoopNextCode
import BtcLean.Impl.ISA.X86.PayToHashTail

/-!
  # The fields of the engine between two scripts of a P2SH input on x86-64

  The proofs about the end of a script of a P2SH input describe the engine by a
  list of its fields. The general loop knows most of them only as words in the
  memory.

  Checked claims:
  * The frame of Step with the words of the general loop fits these proofs.
  * The memory gives the list of the fields, if some of them have the values of a
    P2SH input without witness data.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (View)

variable {vm back main : Word} {m : Memory} {n : Nat} {o : Nat → Word}

/-- Step can work with its frame. -/
theorem held_turn : PayToHash.Tail.Held turnLayout vm (stepSaved vm back o) :=
  ⟨by decide, by simp, of_decide_eq_true rfl⟩

/-- The fields of the engine, read from the memory. The main stack has `n`
items. -/
def viewOf (m : Memory) (vm : Word) (n : Nat) : View where
  flags := readLE m (vm + word 0) 4
  list := readLE m (vm + word 128) 8
  count := readLE m (vm + word 136) 8
  limit := readLE m (vm + word 144) 8
  index := readLE m (vm + word 152) 8
  ordinal := readLE m (vm + word 160) 8
  separator := readLE m (vm + word 168) 8
  saved := (readLE m (vm + word 264) 8, readLE m (vm + word 272) 8, readLE m (vm + word 280) 8)
  items := n
  counted := readLE m (vm + word 376) 8
  script := (readLE m (vm + word 176) 8, readLE m (vm + word 184) 8, readLE m (vm + word 192) 8)
  offset := readLE m (vm + word 204) 4
  seen := readLE m (vm + word 208) 4
  tx i := readLE m (vm + word (8 + 8 * i)) 8
  input := readLE m (vm + word 72) 8
  cache := readLE m (vm + word 88) 8
  fault := readLE m (vm + word 256) 8

/-- The fields that Step expects at the end of a script of a P2SH input without
witness data. No conditional is open, and the altstack is empty. -/
structure Quiet (vm main : Word) (n : Nat) (m : Memory) : Prop where
  /-- The version of the script. -/
  version : readLE m (vm + 80) 2 = 0
  /-- The mark of a P2SH input. -/
  marked : readLE m (vm + 82) 1 = 1
  /-- The tokenizer has no error. -/
  clear : readLE m (vm + 248) 8 = 0
  /-- The slice of the main stack. -/
  stack : readLE m (vm + 288) 8 = main ∧ readLE m (vm + 296) 8 = word n ∧
    readLE m (vm + 304) 8 = word 1003
  /-- Numbers need not have their minimal encoding. -/
  lax : readLE m (vm + 312) 1 = 0
  /-- The altstack. -/
  altStack : readLE m (vm + 328) 8 = 0
  /-- The open conditionals. -/
  closed : readLE m (vm + 360) 8 = 0
  /-- The input has no witness program. -/
  plain : readLE m (vm + 392) 8 = 0
  /-- It has no script path. -/
  tap : readLE m (vm + 424) 8 = 0

/-- The list of the fields. -/
theorem Quiet.fields (q : Quiet vm main n m) :
    Segwit.Holds m vm ((viewOf m vm n).fields main) := by
  simp only [Segwit.Holds, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, q.version, q.marked, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, q.clear, rfl, rfl, rfl, rfl, q.stack.1, q.stack.2.1,
    q.stack.2.2, q.lax, q.altStack, q.closed, rfl, q.plain, q.tap⟩

end BtcLean.Impl.ISA.X86.Loop
