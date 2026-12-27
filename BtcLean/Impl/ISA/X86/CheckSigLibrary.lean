import BtcLean.Impl.ISA.LibraryJoin
import BtcLean.Impl.ISA.X86.CheckSigLinkedHelper
import BtcLean.Impl.ISA.X86.OutsideConfined
import BtcLean.Impl.ISA.X86.SlotLibrary

/-!
  # The outside functions of x86-64 EvalChecksig as one library

  The helper calls storage functions, SHA-256 services and libsecp256k1.
  Their contracts apply at different entry addresses, so one library
  meets all three.

  Checked claims:
  * The joined library covers each contract if the storage functions
    always answer. The slot allocator does.
  * So the conditions of the CHECKSIG theorem on calls can be met.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.SlotHeap (slotHeap)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Secp256k1 (Point)

variable {p : Permissions} {H : Heap (Data p)} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {s : State}

/-- The three contracts as one library. -/
def checkSigLibrary (p : Permissions) (H : Heap (Data p)) (encode : Point → Vector UInt8 64)
    (pair : Nat → Nat → Vector UInt8 64) : Library :=
  ((heapLibrary H).join (CoreSha.library p)).join (secpLibrary p encode pair)

private theorem heap_sha (one : (heapLibrary H).ready s) : ¬(CoreSha.library p).ready s := by
  obtain ⟨j, at_, -⟩ := one
  rintro ⟨k, entry, -⟩
  have same := at_.symm.trans entry.pc
  revert same
  cases j <;> cases k <;> decide

private theorem heap_secp (one : (heapLibrary H).ready s) :
    ¬(secpLibrary p encode pair).ready s := by
  obtain ⟨j, at_, -⟩ := one
  rintro ⟨k, other, -⟩
  have same := at_.symm.trans other
  revert same
  cases j <;> cases k <;> decide

private theorem sha_secp (one : (CoreSha.library p).ready s) :
    ¬(secpLibrary p encode pair).ready s := by
  obtain ⟨j, entry, -⟩ := one
  rintro ⟨k, other, -⟩
  have same := entry.pc.symm.trans other
  revert same
  cases j <;> cases k <;> decide

/-- The joined library covers all three contracts. -/
theorem checkSigLibrary_covers
    (live : ∀ s, (heapLibrary H).ready s → ∃ t, (heapLibrary H).reply s t) :
    (checkSigLibrary p H encode pair).Covers (heapLibrary H) ∧
      (checkSigLibrary p H encode pair).Covers (CoreSha.library p) ∧
      (checkSigLibrary p H encode pair).Covers (secpLibrary p encode pair) :=
  ⟨Library.join_left (Library.join_left (.refl live) fun _ => heap_sha) fun _ => heap_secp,
    Library.join_left (Library.join_right (.refl fun _ => CoreSha.library_replies)
      fun _ one two => heap_sha two one) fun _ => sha_secp,
    Library.join_right (.refl fun _ => secpLibrary_replies) fun _ one two =>
      two.elim (fun heap => heap_secp heap one) fun sha => sha_secp sha one⟩

/-- Each call has a reply that changes only writable bytes, if the storage
functions have such replies. -/
theorem checkSigLibrary_confined (heap : (heapLibrary H).Confined (OwnWrites p)) :
    (checkSigLibrary p H encode pair).Confined (OwnWrites p) :=
  (heap.join sha_confined fun _ _ one two => absurd two (heap_sha one)).join secp_confined
    fun _ _ one two => absurd two (one.elim heap_secp sha_secp)

/-- With the slot allocator the library covers all three contracts. The
conditions on the outside functions can be met together. -/
theorem slotLibrary_covers {blank : Btcd.RiscV.Memory} {arena : Word} {w : Nat}
    (own : ∀ i < 2 ^ w, Data p (arena + word i)) (even : arena.toNat % 16 = 0) (low :
      0 < arena.toNat)
    (fit : arena.toNat + 2 ^ w ≤ 2 ^ 47) :
    ∃ lib : Library, lib.Covers (heapLibrary (slotHeap (Data p) blank arena own)) ∧
      lib.Covers (CoreSha.library p) ∧ lib.Covers (secpLibrary p encode pair) :=
  ⟨_, checkSigLibrary_covers fun _ => slotLibrary_replies own even low fit⟩

end BtcLean.Impl.ISA.X86.CheckSig
