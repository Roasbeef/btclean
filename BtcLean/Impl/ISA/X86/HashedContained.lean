import BtcLean.Impl.ISA.X86.CacheLookups
import BtcLean.Impl.ISA.X86.CompareLibrary
import BtcLean.Impl.ISA.X86.CoreSha256.Helpers
import BtcLean.Impl.ISA.X86.CoreShaLibrary
import BtcLean.Impl.ISA.X86.CoreShortHashLibrary
import BtcLean.Impl.ISA.X86.HeapLibrary
import BtcLean.Impl.ISA.X86.SecpLibrary
import BtcLean.Impl.ISA.X86.ThrowLibrary
import BtcLean.Impl.ISA.X86.Wide.Services
import BtcLean.Impl.ISA.X86.XOnlyLibrary

/-!
  # The outside functions of Core write only to writable memory on x86-64

  Each contract lists the ranges that a function may change. The caller shows
  that they are writable, or they belong to the allocator.

  Checked claims:
  * Every contract of a spend changes only bytes that the program may write. So
    the code and the constants stay in memory during a run.
  * Every contract keeps the thread base, which leads to the stack guard.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1 (Point)
open Wide (writes user Contained frozen_changes)

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {s t : State} {m heap : Memory}
  {rs : List (Word × Nat)} {a b : Word} {n k : Nat}

private theorem back (x a : Word) : a + BitVec.ofNat 64 (x - a).toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

/-- Bytes that nobody uses are writable, and so are the listed ranges. -/
private theorem unused (kept : ∀ x, H.taken m x → Outside rs x → heap x = m x)
    (own : ∀ r ∈ rs, Span (writes p) r.1 r.2) : Frozen (user p) m heap := by
  intro x fixed
  refine kept x (by_contra fun free => fixed ?_) (outside_iff.mpr ?_)
  · have := H.usable m x free
    exact ⟨this.1, this.2.2⟩
  · exact fun r mem hit => fixed (back x r.1 ▸ (own r mem).2 _ hit)

/-- A live block may be returned as well. -/
private theorem block (live : H.block m b k)
    (kept : ∀ x, H.taken m x → Outside ((b, k) :: rs) x → heap x = m x)
    (own : ∀ r ∈ rs, Span (writes p) r.1 r.2) : Frozen (user p) m heap := by
  intro x fixed
  refine kept x (by_contra fun free => fixed ?_) (outside_iff.mpr ?_)
  · have := H.usable m x free
    exact ⟨this.1, this.2.2⟩
  refine List.forall_mem_cons.mpr ⟨fun hit => ?_, fun r mem hit => ?_⟩
  · have := H.lent m b k live _ hit
    exact fixed (back x b ▸ ⟨this.1, this.2.2⟩)
  · exact fixed (back x r.1 ▸ (own r mem).2 _ hit)

/-- The storage functions. -/
theorem heap_contained : Contained p (heapLibrary H) := by
  rintro s t ⟨k, at_, entry, needs⟩ ⟨-, effect⟩
  have effect := effect k at_
  have stack : ∀ r ∈ heapScratch s, Span (writes p) r.1 r.2 :=
    List.forall_mem_singleton.mpr entry.scratch.2
  cases k with
  | malloc => exact unused effect.kept stack
  | new => exact unused effect.kept stack
  | realloc =>
    obtain ⟨-, -, -, n, live⟩ := needs
    exact block live (effect n live).kept stack
  | free =>
    obtain ⟨n, live⟩ := needs
    exact block live (effect n live).kept stack
  | delete => exact block needs effect.kept stack
  | move => exact frozen_changes effect.1 (List.forall_mem_cons.mpr ⟨needs.2.1, stack⟩)

/-- SHA-256. -/
theorem sha_contained : Contained p (CoreSha.library p) := by
  rintro s t ⟨k, entry, needs⟩ ⟨-, effect⟩
  refine frozen_changes (effect k entry.pc).1 ?_
  have stack := entry.scratch.2
  have object := entry.receiver.2.1
  cases k <;> simp only [CoreSha.Service.writes, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true]
  case finalize => exact ⟨stack, object, needs.1⟩
  all_goals exact ⟨stack, object⟩

/-- RIPEMD-160 and SHA-1. -/
theorem short_contained : Contained p (CoreShortHash.library p) := by
  rintro s t ⟨k, h, at_, entry, -, -, object, needs⟩ ⟨-, effect⟩
  refine frozen_changes (effect k h at_).1 ?_
  have stack := entry.scratch.2
  cases k <;> simp only [CoreShortHash.Service.writes, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true]
  case finalize => exact ⟨stack, object.1, needs.1.1⟩
  all_goals exact ⟨stack, object.1⟩

/-- `memcpy` with little stack. -/
theorem helpers_contained : Contained p (CoreSha256.helpers p) := by
  rintro s t ⟨-, entry, -, write, -⟩ ⟨-, changes, -⟩
  exact frozen_changes changes (List.forall_mem_cons.mpr ⟨write,
    List.forall_mem_singleton.mpr entry.scratch.2⟩)

/-- The functions of libsecp256k1 for ECDSA. -/
theorem secp_contained {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64} :
    Contained p (secpLibrary p encode sig) := by
  rintro s t ⟨k, at_, -, entry, -, needs⟩ ⟨-, effect⟩
  have effect := effect k at_
  have stack := entry.scratch.2
  cases k <;> refine frozen_changes effect.1 ?_ <;> simp only [List.forall_mem_cons,
    List.not_mem_nil, false_imp_iff, implies_true, and_true]
  case verify => exact stack
  all_goals exact ⟨stack, needs.1⟩

/-- The functions of libsecp256k1 for x-only keys. -/
theorem xonly_contained {encode : Point → Vector UInt8 64} :
    Contained p (XOnly.library p encode) := by
  rintro s t ⟨k, at_, -, entry, needs⟩ ⟨-, effect⟩
  refine frozen_changes (effect k at_).1 ?_
  have stack := entry.scratch.2
  cases k <;> simp only [XOnly.Service.writes, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true]
  case parse => exact ⟨stack, needs.2.1⟩
  case move => exact ⟨stack, needs.1⟩
  all_goals exact stack

/-- `memcmp`. -/
theorem compare_contained : Contained p (compareLibrary p) :=
  fun _ _ ready reply =>
    frozen_changes reply.2.1 (List.forall_mem_singleton.mpr ready.2.1.scratch.2)

/-- The lookups in the signature cache. -/
theorem lookups_contained {seat : Core.CacheSeat} {known : Option (List UInt8 → Bool)}
    (idle : ∀ r ∈ seat.idle, UserSpan p.writable r.1 r.2) :
    Contained p (CacheGet.lookups p seat known) := by
  cases known with
  | none => exact fun _ _ ready => ready.elim
  | some known =>
    exact fun _ _ ready reply => frozen_changes reply.2.2 (List.forall_mem_cons.mpr
      ⟨ready.abi.scratch.2, idle⟩)

/-- The exception runtime. -/
theorem throw_contained : Contained p (throwLibrary H F) := by
  rintro s t ⟨k, at_, entry, needs⟩ effect
  have effect := effect k at_
  have stack : ∀ r ∈ throwScratch k s, Span (writes p) r.1 r.2 :=
    List.forall_mem_singleton.mpr entry.scratch.2
  cases k with
  | length => exact frozen_changes effect.2.1 stack
  | copy => exact frozen_changes effect.2.1 (List.forall_mem_cons.mpr ⟨needs.2.1, stack⟩)
  | allocate => exact unused effect.2.kept stack
  | describe =>
    obtain ⟨-, write, -, -, -, -, ⟨n, small, size, -⟩, -⟩ := needs
    obtain ⟨rep, grant, -⟩ := effect.2 n small size
    exact unused grant.kept (List.forall_mem_cons.mpr ⟨write, stack⟩)
  | raise =>
    obtain ⟨⟨rep, n, error⟩, -, -, -, pad, g, caught, -⟩ := needs
    obtain ⟨-, mid, one, two⟩ := effect pad g rep n caught error
    have other : s.regs 7 ≠ rep := fun same => error.apart (s.regs 7)
      (by simp [Hits]) (by simp [Hits, same])
    exact (block error.live one.kept stack).trans
      (block (one.blocks _ _ error.object other) two.kept stack)
  | begin => exact unused effect.2.1.kept stack
  | finish => exact unused effect.2.kept stack

/-- The storage functions keep the thread base. -/
theorem heap_steady : Steady (heapLibrary H) := fun _ _ _ reply => reply.1.tls

/-- So does SHA-256. -/
theorem sha_steady : Steady (CoreSha.library p) := fun _ _ _ reply => reply.1.tls

/-- So do SHA-1 and RIPEMD-160. -/
theorem short_steady : Steady (CoreShortHash.library p) := fun _ _ _ reply => reply.1.tls

/-- So does `memcpy`. -/
theorem helpers_steady : Steady (CoreSha256.helpers p) := fun _ _ _ reply => reply.1.tls

/-- So do the functions for ECDSA. -/
theorem secp_steady {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64} :
    Steady (secpLibrary p encode sig) := fun _ _ _ reply => reply.1.tls

/-- So do the functions for x-only keys. -/
theorem xonly_steady {encode : Point → Vector UInt8 64} : Steady (XOnly.library p encode) :=
  fun _ _ _ reply => reply.1.tls

/-- So does `memcmp`. -/
theorem compare_steady : Steady (compareLibrary p) := fun _ _ _ reply => reply.1.tls

/-- So do the lookups in the signature cache. -/
theorem lookups_steady {seat : Core.CacheSeat} {known : Option (List UInt8 → Bool)} :
    Steady (CacheGet.lookups p seat known) := by
  cases known with
  | none => exact fun _ _ ready => ready.elim
  | some known => exact fun _ _ _ reply => reply.1.tls

/-- So does the exception runtime. -/
theorem throw_steady : Steady (throwLibrary H F) := by
  rintro s t ⟨k, at_, entry, needs⟩ effect
  have effect := effect k at_
  cases k with
  | raise =>
    obtain ⟨⟨rep, n, error⟩, -, -, -, pad, g, caught, -⟩ := needs
    exact (effect pad g rep n caught error).1.tls
  | _ => exact effect.1.tls

end BtcLean.Impl.ISA.X86.ScriptHash
