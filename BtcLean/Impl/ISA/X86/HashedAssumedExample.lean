import BtcLean.Impl.ISA.X86.HashedAssumed
import BtcLean.Impl.ISA.X86.ScriptHashOutside

/-!
  # The remaining contracts do not contradict each other on x86-64

  Two contracts are about `memcpy`: the one of the exception runtime and the
  one that the linked hash functions use. The second one is the stronger one,
  because it grants less stack.

  Checked claims:
  * `Assumed.extend`: a library with the contracts of the spend proofs can also
    get the contract that the hash functions use.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.ISA.EvalImages (coreAMD64MemcpyPLTBase)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Secp256k1 (Point)
open CoreSha256 (helpers helpers_live)

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64} {s t : State}
  {seat : Core.CacheSeat} {known : Option (List UInt8 → Bool)}

/-- `memcpy` with little stack follows the contract with more stack. -/
theorem small_copied (pc : s.pc = coreAMD64MemcpyPLTBase) (reply : (helpers p).reply s t) :
    (throwLibrary H F).reply s t := by
  intro k at_
  obtain rfl : k = .copy := ThrowService.base_inj (at_.symm.trans pc)
  obtain ⟨back, changes, bytes, -⟩ := reply
  refine ⟨back, fun x out => changes x fun r mem => ?_, bytes⟩
  simp only [CoreSha256.copyWrites, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact out _ (.head _)
  · have := out _ (.tail _ (.head _))
    change 4096 ≤ (x - (s.regs 4 - 4096#64)).toNat at this
    change 1024 ≤ (x - (s.regs 4 - 1024#64)).toNat
    bv_omega

/-- A library with the contracts of the spend proofs and the one of `memcpy`
for the hash functions. -/
def extended (p : Permissions) (lib : Library) : Library :=
  Library.patch (helpers p).ready (helpers p) lib

/-- It has all contracts of `Assumed`. -/
theorem Assumed.extend (raise : lib.Covers (throwLibrary H F))
    (functions : Outside p H lib encode pair) (keys : lib.Covers (XOnly.library p encode))
    (lookup : lib.Covers (CacheGet.lookups p seat known))
    (idle : ∀ r ∈ seat.idle, UserSpan p.writable r.1 r.2) :
    Assumed p H F (extended p lib) encode pair seat known := by
  have other {part : Library} (cover : lib.Covers part)
      (out : ∀ s, part.ready s → s.pc ≠ coreAMD64MemcpyPLTBase) : (extended p lib).Covers part :=
    Library.patch_base cover fun s ready one => out s ready one.1
  refine {
    heap := other functions.heap ?_
    raise := Library.patch_shared raise fun s one _ =>
      ⟨one, helpers_live p s, fun _ => small_copied one.1⟩
    helpers := Library.patch_own (fun s _ => helpers_live p s) fun s both => absurd both.1 both.2
    secp := other functions.secp ?_
    keys := other keys ?_
    compare := other functions.compare ?_
    lookup := other lookup ?_
    idle := idle }
  · rintro s ⟨k, at_, -⟩
    rw [at_]
    cases k <;> decide
  · rintro s ⟨k, at_, -⟩
    rw [at_]
    cases k <;> decide
  · rintro s ⟨k, at_, -⟩
    rw [at_]
    cases k <;> decide
  · exact fun s ready => ready.1 ▸ by decide
  · exact fun s ready => CacheGet.lookups_entry ready ▸ by decide

end BtcLean.Impl.ISA.X86.ScriptHash
