import BtcLean.Impl.ISA.X86.HashedContained

/-!
  # The functions of a spend in Core without proved code on x86-64

  VerifyScript calls the storage functions, the C++ exception runtime, the C
  library and libsecp256k1. Their contracts are assumptions about the
  library. The hash functions are not among them.

  Checked claims:
  * `Assumed.narrow`: a library with these contracts has a part that answers
    only the calls of the contracts. This part has the contracts too.
  * `Assumed.contained`, `Assumed.steady`: this part changes only bytes that the
    program may write, and it keeps the thread base.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Secp256k1 (Point)
open Core (CacheSeat)
open Wide (Contained)

/-- The library has the contracts of all functions without proved code. `known` tells which
entries the signature cache at `seat` holds, if the checker has one. -/
structure Assumed (p : Permissions) (H : Heap (Data p)) (F : Flight H) (lib : Library)
    (encode : Point → Vector UInt8 64) (pair : Nat → Nat → Vector UInt8 64) (seat : CacheSeat)
    (known : Option (List UInt8 → Bool)) : Prop where
  /-- The allocator and `memmove`. -/
  heap : lib.Covers (heapLibrary H)
  /-- The exception runtime, `strlen` and `memcpy`. -/
  raise : lib.Covers (throwLibrary H F)
  /-- `memcpy` with little stack. -/
  helpers : lib.Covers (CoreSha256.helpers p)
  /-- The functions of libsecp256k1 for ECDSA. -/
  secp : lib.Covers (secpLibrary p encode pair)
  /-- The functions of libsecp256k1 for x-only keys. -/
  keys : lib.Covers (XOnly.library p encode)
  /-- The comparison of two byte ranges. -/
  compare : lib.Covers (compareLibrary p)
  /-- The lookups in the signature cache. -/
  lookup : lib.Covers (CacheGet.lookups p seat known)
  /-- A lookup may change the lock and the marks of the cache. -/
  idle : ∀ r ∈ seat.idle, UserSpan p.writable r.1 r.2

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64} {s : State}
  {seat : CacheSeat} {known : Option (List UInt8 → Bool)}

/-- The state is a call that one of the contracts admits. -/
def Admitted (p : Permissions) (H : Heap (Data p)) (F : Flight H) (encode : Point → Vector UInt8 64)
    (pair : Nat → Nat → Vector UInt8 64) (seat : CacheSeat) (known : Option (List UInt8 → Bool))
    (s : State) : Prop :=
  ∃ part ∈ [heapLibrary H, throwLibrary H F, CoreSha256.helpers p,
    secpLibrary p encode pair, XOnly.library p encode, compareLibrary p,
    CacheGet.lookups p seat known], part.ready s

private theorem asked {part : Library} (mem : part ∈ [heapLibrary H, throwLibrary H F,
    CoreSha256.helpers p, secpLibrary p encode pair, XOnly.library p encode,
    compareLibrary p, CacheGet.lookups p seat known]) (s : State)
    (ready : part.ready s) :
    Admitted p H F encode pair seat known s := ⟨part, mem, ready⟩

/-- The part of the library for the calls of the contracts. -/
theorem Assumed.narrow (h : Assumed p H F lib encode pair seat known) :
    Assumed p H F (lib.only (Admitted p H F encode pair seat known)) encode pair seat known where
  heap := h.heap.only (asked (by simp))
  raise := h.raise.only (asked (by simp))
  helpers := h.helpers.only (asked (by simp))
  secp := h.secp.only (asked (by simp))
  keys := h.keys.only (asked (by simp))
  compare := h.compare.only (asked (by simp))
  lookup := h.lookup.only (asked (by simp))
  idle := h.idle

/-- Every such call is admitted and has a reply, and each reply is one that a
contract allows. -/
private theorem answered (h : Assumed p H F lib encode pair seat known)
    (call : Admitted p H F encode pair seat known s) :
    ∃ part : Library, (Contained p part ∧ Steady part) ∧ part.ready s ∧ lib.ready s ∧
      (∃ t, lib.reply s t) ∧ ∀ t, lib.reply s t → part.reply s t := by
  obtain ⟨part, mem, ready⟩ := call
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, ⟨heap_contained, heap_steady⟩, ready, h.heap s ready⟩
  · exact ⟨_, ⟨throw_contained, throw_steady⟩, ready, h.raise s ready⟩
  · exact ⟨_, ⟨helpers_contained, helpers_steady⟩, ready, h.helpers s ready⟩
  · exact ⟨_, ⟨secp_contained, secp_steady⟩, ready, h.secp s ready⟩
  · exact ⟨_, ⟨xonly_contained, xonly_steady⟩, ready, h.keys s ready⟩
  · exact ⟨_, ⟨compare_contained, compare_steady⟩, ready, h.compare s ready⟩
  · exact ⟨_, ⟨lookups_contained h.idle, lookups_steady⟩, ready, h.lookup s ready⟩

/-- This part changes only writable bytes. -/
theorem Assumed.contained (h : Assumed p H F lib encode pair seat known) :
    Contained p (lib.only (Admitted p H F encode pair seat known)) := by
  rintro s t ⟨-, call⟩ reply
  obtain ⟨part, only, ready, -, -, allowed⟩ := answered h call
  exact only.1 s t ready (allowed t reply)

/-- It keeps the thread base. -/
theorem Assumed.steady (h : Assumed p H F lib encode pair seat known) :
    Steady (lib.only (Admitted p H F encode pair seat known)) := by
  rintro s t ⟨-, call⟩ reply
  obtain ⟨part, only, ready, -, -, allowed⟩ := answered h call
  exact only.2 s t ready (allowed t reply)

/-- A run with this part is a run with the library. -/
theorem Assumed.widen (h : Assumed p H F lib encode pair seat known) :
    lib.Covers (lib.only (Admitted p H F encode pair seat known)) := by
  rintro s ⟨ready, call⟩
  obtain ⟨-, -, -, -, answer, -⟩ := answered h call
  exact ⟨ready, answer, fun _ reply => reply⟩

/-- Every call of this part has a reply. -/
theorem Assumed.live (h : Assumed p H F lib encode pair seat known)
    (ready : (lib.only (Admitted p H F encode pair seat known)).ready s) : ∃ t, lib.reply s t :=
  (h.widen s ready).2.1

end BtcLean.Impl.ISA.X86.ScriptHash
