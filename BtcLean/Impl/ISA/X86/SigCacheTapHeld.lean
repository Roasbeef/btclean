import BtcLean.Impl.ISA.X86.SigCacheTapCache

/-!
  # A signature cache of btcd that finds only valid BIP340 checks

  The contract `TapCache` asks for a family of caches for which CheckSignature
  returns the BIP340 verdict. The family `Held` is one: either the cache is nil,
  or its Exists method finds only checks that pass and its Add method returns.
  This module gives the contract for every cache that the caller passes in that
  family, so that the Taproot theorems need only facts about the cache itself.

  Checked claims:
  * A cache that is nil, or whose code is linked and whose two methods meet their
    contracts, meets `TapCache` with the family `Held`.
-/

namespace BtcLean.Impl.ISA.X86.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages

variable {p : Permissions} {lib : Library} {H : GoHeap} {e most fee dc feeC : Nat}
  {I : Word → Prop} {start : Memory} {sc : Word}

/-- For the cache at `sc`, nil or with linked code and with methods that meet
their contracts in every memory that keeps the inputs, and with the code of memmove when it is not
nil, CheckSignature returns the BIP340 verdict in the frame of the Taproot
verifier. -/
theorem TapCache.held (calls : SchnorrCalls p lib H e most fee) (copies : Copies p lib H)
    (cache : sc ≠ 0 →
      Linked p I start (btcdAMD64SigCacheCheckBase, btcdAMD64SigCacheCheck) ∧
      Linked p I start (btcdAMD64SigCacheExistsBase, btcdAMD64SigCacheExists) ∧
      Linked p I start (btcdAMD64SigCacheAddBase, btcdAMD64SigCacheAdd) ∧
      ∀ K heap, (∀ x, I x → K x) → (∀ x, I x → heap x = start x) →
        Finds p lib H dc feeC K heap sc ∧ Adds p lib H dc feeC K heap sc)
    (move : sc ≠ 0 → Linked p I start (btcdAMD64MemmoveBase, btcdAMD64Memmove)) :
    TapCache p lib H (264 + dc + e) most (feeC + fee + feeC) I start sc := by
  refine ⟨fun K heap sc => Held p lib H dc feeC K heap sc, tapChecks_held calls copies,
    ⟨fun J heap sub same => ?_, move⟩⟩
  by_cases zero : sc = 0
  · exact .inl zero
  obtain ⟨check, find, add, runs⟩ := cache zero
  exact .inr ⟨zero, linked_now check sub same, linked_now find sub same, linked_now add sub same,
    (runs J heap sub same).1, (runs J heap sub same).2⟩

end BtcLean.Impl.ISA.X86.SigCache
