import BtcLean.Impl.ISA.X86.ScriptHashLibrary
import BtcLean.Impl.ISA.X86.ThrowSlotLibrary

/-!
  # The exception runtime beside the other outside functions on x86-64

  Checked claims:
  * With the slot allocator one library covers the contract of the exception
    runtime and every contract of the P2SH theorems. So the assumption about
    exceptions does not contradict the other assumptions about calls.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.SlotHeap (slotHeap)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Secp256k1 (Point)

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {s : State}

/-- The five contracts and the exception runtime as one library. -/
def throwSpendLibrary (p : Permissions) (H : Heap (Data p)) (F : Flight H)
    (encode : Point → Vector UInt8 64) (pair : Nat → Nat → Vector UInt8 64) : Library :=
  (spendLibrary p H encode pair).join (throwLibrary H F)

/-- The entries of the exception runtime. -/
def throwEntries : List Word := [coreAMD64StrlenPLTBase, coreAMD64MemcpyPLTBase,
  coreAMD64AllocateExceptionBase, coreAMD64RuntimeErrorBase, coreAMD64ThrowBase,
  coreAMD64BeginCatchBase, coreAMD64EndCatchBase]

/-- Each of its calls starts at one of them. -/
theorem throw_entry (ready : (throwLibrary H F).ready s) : s.pc ∈ throwEntries := by
  obtain ⟨k, at_, -⟩ := ready
  rw [at_]
  cases k <;> decide

/-- No other call starts at one of them. -/
private theorem spending (ready : (spendLibrary p H encode pair).ready s) :
    s.pc ∉ throwEntries := by
  rcases ready with (((heap | sha) | secp) | short) | compare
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

/-- The joined library covers the exception runtime, if every admitted call
of the runtime has a reply. It also covers what the other library covers. -/
theorem throwSpendLibrary_covers
    (raises : ∀ s, (throwLibrary H F).ready s → ∃ t, (throwLibrary H F).reply s t) :
    (throwSpendLibrary p H F encode pair).Covers (throwLibrary H F) ∧
      ∀ part : Library, (spendLibrary p H encode pair).Covers part →
        (throwSpendLibrary p H F encode pair).Covers part :=
  ⟨Library.join_right (.refl raises) fun _ one two => spending two (throw_entry one),
    fun _ cover => Library.join_left cover fun s one two =>
      spending (cover s one).1 (throw_entry two)⟩

/-- With the slot allocator one library covers all contracts. -/
theorem slotThrowLibrary_covers {blank : Btcd.RiscV.Memory} {arena : Word} {w : Nat}
    (own : ∀ i < 2 ^ w, Data p (arena + word i)) (even : arena.toNat % 16 = 0)
    (low : 0 < arena.toNat) (fit : arena.toNat + 2 ^ w ≤ 2 ^ 47) :
    ∃ F : Flight (slotHeap (Data p) blank arena own), ∃ lib : Library,
      lib.Covers (throwLibrary _ F) ∧ lib.Covers (heapLibrary (slotHeap (Data p) blank arena own)) ∧
      lib.Covers (CoreSha.library p) ∧ lib.Covers (secpLibrary p encode pair) ∧
      lib.Covers (CoreShortHash.library p) ∧ lib.Covers (compareLibrary p) := by
  have live s := slotLibrary_replies (p := p) (blank := blank) (s := s) own even low fit
  obtain ⟨raise, first⟩ := throwSpendLibrary_covers (encode := encode) (pair := pair)
    fun _ => throwLibrary_replies own even low fit
  obtain ⟨heap, sha, secp, short, compare⟩ :=
    spendLibrary_covers (encode := encode) (pair := pair) live
  exact ⟨_, _, raise, first _ heap, first _ sha, first _ secp, first _ short, first _ compare⟩

end BtcLean.Impl.ISA.X86.ScriptHash
