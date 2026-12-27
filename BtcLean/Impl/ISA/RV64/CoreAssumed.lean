import BtcLean.Impl.ISA.RV64.CoreContained

/-!
  # The functions of a spend in Core without proved code on RV64

  VerifyScript calls the storage functions, the C++ exception runtime, the C
  library, libgcc and libsecp256k1. Their contracts are assumptions about the
  library. The hash functions are not among them.

  Checked claims:
  * `Assumed.narrow`: a library with these contracts has a part that answers
    only the calls of the contracts. This part has the contracts too.
  * `Assumed.contained`: this part changes only bytes that the program may
    write.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (State)
open BtcLean.Secp256k1 (Point)
open CoreSpend (Data heapLibrary secpLibrary throwLibrary)
open Wide

/-- The library has the contracts of all functions without proved code. -/
structure Assumed (p : Permissions) (H : Heap (Data p)) (F : Flight H) (lib : Library)
    (encode : Point → Vector UInt8 64) (pair : Nat → Nat → Vector UInt8 64) : Prop where
  /-- The allocator, `memmove` and `memcpy`. -/
  heap : lib.Covers (heapLibrary H)
  /-- The exception runtime. -/
  raise : lib.Covers (throwLibrary H F)
  /-- `memcpy` and `memset`. -/
  bytes : lib.Covers (Chain.byteLibrary p)
  /-- `memcpy` with little stack and the byte swaps. -/
  helpers : lib.Covers (CoreSha256.helpers p)
  /-- The functions of libsecp256k1 for ECDSA. -/
  secp : lib.Covers (secpLibrary p encode pair)
  /-- The functions of libsecp256k1 for x-only keys. -/
  keys : lib.Covers (XOnly.library p encode)
  /-- The comparison of two byte ranges. -/
  compare : lib.Covers (compareLibrary p)
  /-- The test of a guard. -/
  guards : lib.Covers (guardLibrary p)

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64} {s : State}

/-- The state is a call that one of the contracts admits. -/
def Asked (p : Permissions) (H : Heap (Data p)) (F : Flight H) (encode : Point → Vector UInt8 64)
    (pair : Nat → Nat → Vector UInt8 64) (s : State) : Prop :=
  ∃ part ∈ [heapLibrary H, throwLibrary H F, Chain.byteLibrary p, CoreSha256.helpers p,
    secpLibrary p encode pair, XOnly.library p encode, compareLibrary p,
    guardLibrary p], part.ready s

private theorem asked {part : Library} (mem : part ∈ [heapLibrary H, throwLibrary H F,
    Chain.byteLibrary p, CoreSha256.helpers p, secpLibrary p encode pair, XOnly.library p encode,
    compareLibrary p, guardLibrary p]) (s : State) (ready : part.ready s) :
    Asked p H F encode pair s := ⟨part, mem, ready⟩

/-- The part of the library for the calls of the contracts. -/
theorem Assumed.narrow (h : Assumed p H F lib encode pair) :
    Assumed p H F (lib.only (Asked p H F encode pair)) encode pair where
  heap := h.heap.only (asked (by simp))
  raise := h.raise.only (asked (by simp))
  bytes := h.bytes.only (asked (by simp))
  helpers := h.helpers.only (asked (by simp))
  secp := h.secp.only (asked (by simp))
  keys := h.keys.only (asked (by simp))
  compare := h.compare.only (asked (by simp))
  guards := h.guards.only (asked (by simp))

/-- Every such call is admitted and has a reply, and each reply is one that a
contract allows. -/
private theorem answered (h : Assumed p H F lib encode pair)
    (call : Asked p H F encode pair s) : ∃ part : Library, Contained p part ∧ part.ready s ∧
      lib.ready s ∧ (∃ t, lib.reply s t) ∧ ∀ t, lib.reply s t → part.reply s t := by
  obtain ⟨part, mem, ready⟩ := call
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, heap_contained, ready, h.heap s ready⟩
  · exact ⟨_, throw_contained, ready, h.raise s ready⟩
  · exact ⟨_, byte_contained, ready, h.bytes s ready⟩
  · exact ⟨_, helpers_contained, ready, h.helpers s ready⟩
  · exact ⟨_, secp_contained, ready, h.secp s ready⟩
  · exact ⟨_, xonly_contained, ready, h.keys s ready⟩
  · exact ⟨_, compare_contained, ready, h.compare s ready⟩
  · exact ⟨_, guard_contained, ready, h.guards s ready⟩

/-- This part changes only writable bytes. -/
theorem Assumed.contained (h : Assumed p H F lib encode pair) :
    Contained p (lib.only (Asked p H F encode pair)) := by
  rintro s t ⟨-, call⟩ reply
  obtain ⟨part, only, ready, -, -, allowed⟩ := answered h call
  exact only s t ready (allowed t reply)

/-- A run with this part is a run with the library. -/
theorem Assumed.widen (h : Assumed p H F lib encode pair) :
    lib.Covers (lib.only (Asked p H F encode pair)) := by
  rintro s ⟨ready, call⟩
  obtain ⟨-, -, -, -, answer, -⟩ := answered h call
  exact ⟨ready, answer, fun _ reply => reply⟩

/-- Every call of this part has a reply. -/
theorem Assumed.live (h : Assumed p H F lib encode pair)
    (ready : (lib.only (Asked p H F encode pair)).ready s) : ∃ t, lib.reply s t :=
  (h.widen s ready).2.1

end BtcLean.Impl.ISA.RV64.CoreScriptHash
