import BtcLean.Impl.ISA.RV64.CoreAssumed
import BtcLean.Impl.ISA.RV64.CoreScriptHashOutside

/-!
  # The remaining contracts do not contradict each other on RV64

  Three contracts are about `memcpy`: the one of the storage functions, the one
  of the C library and the one that the linked hash functions use. The last one is
  the strongest, because it grants the least stack.

  Checked claims:
  * `Assumed.extend`: a library with the contracts of the spend proofs can also
    get the ones of the C library and of libgcc.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (State)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Secp256k1 (Point)
open CoreSpend (Data HeapService heapLibrary secpLibrary throwLibrary)
open CoreSha256 (Helper helpers helpers_live)

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib part : Library}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64} {s t : State}
  {seat : Core.CacheSeat} {known : Option (List UInt8 → Bool)}

/-- The entries of `memcpy`, `memset` and the byte swaps. -/
def smallEntries : List (BitVec 64) := [0x60d60, 0x60ea0, 0x60220, 0x60c40]

/-- `memcpy` and `memset` start at one of them. -/
theorem byte_entry (ready : (Chain.byteLibrary p).ready s) : s.pc ∈ smallEntries := by
  rcases ready with ⟨-, ⟨at_, -⟩ | ⟨at_, -⟩⟩ <;> rw [at_] <;> decide

/-- So do `memcpy` with little stack and the byte swaps. -/
theorem helper_entry (ready : (helpers p).ready s) : s.pc ∈ smallEntries := by
  obtain ⟨-, k, at_, -⟩ := ready
  rw [at_]
  cases k <;> decide

/-- `memcpy` with little stack follows the contract with more stack. -/
theorem small_copied (k : Helper) (at_ : s.pc = coreRV64MemcpyPLTBase) (pc : s.pc = k.base)
    (effect : k.effect s t) : CoreSpend.Copied s t := by
  have same := at_.symm.trans pc
  obtain rfl : k = .copy := by
    revert same
    cases k <;> decide
  obtain ⟨changes, bytes, result⟩ := effect
  refine ⟨changes.parts ?_, bytes, result⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨_, List.mem_cons_self, .refl⟩, ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
    fun x hit => ?_⟩⟩
  simp only [Hits] at hit ⊢
  generalize s.regs 2 = sp at *
  bv_omega

/-- The storage contract is about `memcpy` at one of the small entries. -/
theorem heap_copy (ready : (heapLibrary H).ready s) (in_ : s.pc ∈ smallEntries) :
    s.pc = coreRV64MemcpyPLTBase ∧ ∀ k : HeapService, s.pc = k.base → k = .copy := by
  obtain ⟨k, at_, -⟩ := ready
  rw [at_] at in_ ⊢
  cases k with
  | copy => exact ⟨rfl, fun j eq => (CoreSpend.HeapService.base_inj eq).symm⟩
  | _ => exact absurd in_ (by decide)

/-- A library with the contracts of the spend proofs and the ones of the C
library and of libgcc. -/
def extended (p : Permissions) (lib : Library) : Library :=
  Library.patch (helpers p).ready (helpers p)
    (Library.patch (Chain.byteLibrary p).ready (Chain.byteLibrary p) lib)

/-- It has all contracts of `Assumed`. -/
theorem Assumed.extend (raise : lib.Covers (throwLibrary H F))
    (functions : Outside p H lib encode pair) (keys : lib.Covers (XOnly.library p encode))
    (lookup : lib.Covers (CacheGet.lookups p seat known))
    (idle : ∀ r ∈ seat.idle, Span p.writable r.1 r.2) :
    Assumed p H F (extended p lib) encode pair seat known := by
  have other {part : Library} (cover : lib.Covers part)
      (out : ∀ s, part.ready s → s.pc ∉ smallEntries) : (extended p lib).Covers part :=
    Library.patch_base (Library.patch_base cover fun s ready one => out s ready (byte_entry one))
      fun s ready one => out s ready (helper_entry one)
  refine {
    heap := Library.patch_shared (Library.patch_shared functions.heap ?_) ?_
    raise := other raise ?_
    bytes := Library.patch_shared (Library.patch_own (Chain.byteLibrary_live p) ?_) ?_
    helpers := Library.patch_own (fun _ => helpers_live) ?_
    secp := other functions.secp ?_
    keys := other keys ?_
    compare := other functions.compare ?_
    guards := other functions.guards ?_
    lookup := other lookup ?_
    idle := idle }
  · intro s one two
    obtain ⟨at_, only⟩ := heap_copy two (byte_entry one)
    refine ⟨one, Chain.byteLibrary_live p s one, fun t reply => ⟨reply.1, fun k pc => ?_⟩⟩
    obtain rfl := only k pc
    exact reply.2.1 at_
  · intro s one two
    obtain ⟨at_, only⟩ := heap_copy two (helper_entry one)
    refine ⟨one, helpers_live one, fun t reply => ⟨reply.1, fun k pc => ?_⟩⟩
    obtain rfl := only k pc
    obtain ⟨-, j, pc', -⟩ := one
    exact small_copied j at_ pc' (reply.2 j pc')
  · rintro s ⟨k, at_, -⟩
    rw [at_]
    cases k <;> decide
  · exact fun s both => absurd both.1 both.2
  · intro s one two
    refine ⟨one, helpers_live one, fun t reply => ?_⟩
    obtain ⟨-, j, pc, -⟩ := one
    refine ⟨reply.1, fun at_ => small_copied j at_ pc (reply.2 j pc), fun at_ => ?_⟩
    refine absurd (at_.symm.trans pc) ?_
    cases j <;> decide
  · exact fun s both => absurd both.1 both.2
  · rintro s ⟨k, at_, -⟩
    rw [at_]
    cases k <;> decide
  · rintro s ⟨k, entry, -⟩
    rw [entry.pc]
    cases k <;> decide
  · exact fun s ready => ready.1 ▸ by decide
  · exact fun s ready => ready.1 ▸ by decide
  · exact fun s ready => CacheGet.lookups_entry ready ▸ by decide

end BtcLean.Impl.ISA.RV64.CoreScriptHash
