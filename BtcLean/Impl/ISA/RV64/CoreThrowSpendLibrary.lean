import BtcLean.Impl.ISA.RV64.CoreScriptHashOutside
import BtcLean.Impl.ISA.RV64.CoreThrowSlotLibrary

/-!
  # The exception runtime beside the other outside functions on RV64

  Checked claims:
  * With the slot allocator one library covers the contract of the exception
    runtime and every contract of the P2SH theorems. So the assumption about
    exceptions does not contradict the other assumptions about calls.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.SlotHeap (slotHeap)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1 (Point)
open CoreSpend (Data heapLibrary throwLibrary throwLibrary_replies slotLibrary_replies)

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {s : State}

/-- The six contracts and the exception runtime as one library. -/
def throwSpendLibrary (p : Permissions) (H : Heap (Data p)) (F : Flight H)
    (encode : Point → Vector UInt8 64) (pair : Nat → Nat → Vector UInt8 64) : Library :=
  (spendLibrary p H encode pair).join (throwLibrary H F)

/-- The entries of the exception runtime. -/
def throwEntries : List Word := [coreRV64StrlenPLTBase, coreRV64AllocateExceptionBase,
  coreRV64RuntimeErrorBase, coreRV64ThrowBase, coreRV64BeginCatchBase, coreRV64EndCatchBase]

/-- Each of its calls starts at one of them. -/
theorem throw_entry (ready : (throwLibrary H F).ready s) : s.pc ∈ throwEntries := by
  obtain ⟨k, at_, -⟩ := ready
  rw [at_]
  cases k <;> decide

/-- No other call of a spend before Taproot starts at one of them. -/
theorem spend_entry (ready : (spendLibrary p H encode pair).ready s) :
    s.pc ∉ throwEntries := by
  rcases ready with ((((heap | sha) | secp) | short) | compare) | guard_
  · obtain ⟨j, at_, -⟩ := heap
    rw [at_]
    cases j <;> decide
  · obtain ⟨j, entry, -⟩ := sha
    rw [entry.pc]
    cases j <;> decide
  · obtain ⟨j, at_, -⟩ := secp
    rw [at_]
    cases j <;> decide
  · obtain ⟨j, h, at_, -⟩ := short
    rw [at_]
    cases j <;> cases h <;> decide
  · rw [compare.1]
    decide
  · rw [guard_.1]
    decide

/-- With the slot allocator one library covers all contracts. -/
theorem outside_throwing (blank : Memory) {arena : Word} {w : Nat}
    (own : ∀ i < 2 ^ w, Data p (arena + word i)) (even : arena.toNat % 16 = 0)
    (low : 0 < arena.toNat) (fit : arena.toNat + 2 ^ w ≤ 2 ^ 47)
    (encode : Point → Vector UInt8 64) (pair : Nat → Nat → Vector UInt8 64) :
    ∃ F : Flight (slotHeap (Data p) blank arena own), ∃ lib : Library,
      lib.Covers (throwLibrary _ F) ∧
      Outside p (slotHeap (Data p) blank arena own) lib encode pair := by
  obtain ⟨heap, sha, secp, short, compare, guards⟩ :=
    spendLibrary_covers (H := slotHeap (Data p) blank arena own) (encode := encode) (pair := pair)
      fun _ => slotLibrary_replies own even low fit
  have old {part : Library} (cover : (spendLibrary p _ encode pair).Covers part) :
      (throwSpendLibrary p (slotHeap (Data p) blank arena own) (Flight.free _) encode pair).Covers
        part :=
    Library.join_left cover fun s one two => spend_entry (cover s one).1 (throw_entry two)
  exact ⟨Flight.free _, _, Library.join_right
    (.refl fun _ => throwLibrary_replies own even low fit)
    fun _ one two => spend_entry two (throw_entry one),
    ⟨old heap, old sha, old secp, old short, old compare, old guards⟩⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash
