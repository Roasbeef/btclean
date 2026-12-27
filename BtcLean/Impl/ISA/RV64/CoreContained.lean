import BtcLean.Impl.ISA.RV64.CacheLookups
import BtcLean.Impl.ISA.RV64.Chain.ByteLibrary
import BtcLean.Impl.ISA.RV64.CoreCompareLibrary
import BtcLean.Impl.ISA.RV64.CoreGuardLibrary
import BtcLean.Impl.ISA.RV64.CoreHeapLibrary
import BtcLean.Impl.ISA.RV64.CoreSecpLibrary
import BtcLean.Impl.ISA.RV64.CoreSha256.Helpers
import BtcLean.Impl.ISA.RV64.CoreShaLibrary
import BtcLean.Impl.ISA.RV64.CoreShortHashLibrary
import BtcLean.Impl.ISA.RV64.CoreThrowLibrary
import BtcLean.Impl.ISA.RV64.WideServices
import BtcLean.Impl.ISA.RV64.XOnlyLibrary

/-!
  # The outside functions of Core write only to writable memory on RV64

  Each contract lists the ranges that a function may change. The caller shows
  that they are writable, or they belong to the allocator.

  Checked claims:
  * Every contract of a spend changes only bytes that the program may write. So
    the code and the constants stay in memory during a run.
-/

namespace BtcLean.Impl.ISA.RV64.Wide

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1 (Point)
open CoreSpend (Data heapLibrary secpLibrary throwLibrary HeapService SecpService ThrowService)

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {s t : State} {m heap : Memory}
  {rs : List (Word × Nat)} {a b : Word} {n k : Nat}

private theorem back (x a : Word) : a + BitVec.ofNat 64 (x - a).toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

/-- Bytes that nobody uses are writable, and so are the listed ranges. -/
private theorem unused (kept : ∀ x, H.taken m x → Outside rs x → heap x = m x)
    (own : ∀ r ∈ rs, Span p.writable r.1 r.2) : Frozen p m heap := by
  intro x fixed
  refine kept x (by_contra fun free => fixed (H.usable m x free).2) (outside_iff.mpr ?_)
  exact fun r mem hit => fixed (back x r.1 ▸ (own r mem).2 _ hit)

/-- A live block may be returned as well. -/
private theorem block (live : H.block m b k)
    (kept : ∀ x, H.taken m x → Outside ((b, k) :: rs) x → heap x = m x)
    (own : ∀ r ∈ rs, Span p.writable r.1 r.2) : Frozen p m heap := by
  intro x fixed
  refine kept x (by_contra fun free => fixed (H.usable m x free).2) (outside_iff.mpr ?_)
  refine List.forall_mem_cons.mpr ⟨fun hit => ?_, fun r mem hit => ?_⟩
  · exact fixed (back x b ▸ (H.lent m b k live _ hit).2)
  · exact fixed (back x r.1 ▸ (own r mem).2 _ hit)

/-- The storage functions. -/
theorem heap_contained : Contained p (heapLibrary H) := by
  rintro s t ⟨k, at_, entry, needs⟩ ⟨-, effect⟩
  have effect := effect k at_
  have stack : ∀ r ∈ CoreSpend.heapScratch s, Span p.writable r.1 r.2 :=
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
  | move => exact .changes effect.1 (List.forall_mem_cons.mpr ⟨needs.2.1, stack⟩)
  | copy => exact .changes effect.1 (List.forall_mem_cons.mpr ⟨needs.1.2.1, stack⟩)

/-- The hash functions. -/
theorem sha_contained : Contained p (CoreSha.library p) := by
  rintro s t ⟨k, entry, needs⟩ ⟨-, effect⟩
  have changes := (effect k entry.pc).1
  refine .changes changes ?_
  have stack := entry.scratch.2
  cases k <;> simp only [CoreSha.Service.writes, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true]
  case finalize => exact ⟨stack, needs.1.2.2.1, needs.2.1⟩
  case write => exact ⟨stack, needs.1.2.2.1⟩
  case output => exact ⟨stack, needs.1.2.2.1⟩
  case copy => exact ⟨stack, needs.1⟩
  case fill => exact ⟨stack, needs.1⟩
  all_goals exact ⟨stack, needs.2.2.1⟩

/-- `memcpy` and `memset`. -/
theorem byte_contained : Contained p (Chain.byteLibrary p) := by
  rintro s t ⟨entry, ⟨at_, needs⟩ | ⟨at_, needs⟩⟩ ⟨-, copied, filled⟩
  · exact .changes (copied at_).1 (List.forall_mem_cons.mpr ⟨needs.1.2.1,
      List.forall_mem_singleton.mpr entry.scratch.2⟩)
  · exact .changes (filled at_).1 (List.forall_mem_cons.mpr ⟨needs.1,
      List.forall_mem_singleton.mpr entry.scratch.2⟩)

/-- The functions behind the hash functions. -/
theorem helpers_contained : Contained p (CoreSha256.helpers p) := by
  rintro s t ⟨-, k, at_, needs⟩ ⟨-, effect⟩
  have effect := effect k at_
  cases k with
  | copy =>
    exact .changes effect.1 (List.forall_mem_cons.mpr ⟨needs.2.2.1,
      List.forall_mem_singleton.mpr needs.1.write⟩)
  | swap4 => exact fun x _ => congrFun effect.1 x
  | swap8 => exact fun x _ => congrFun effect.1 x

/-- The functions of libsecp256k1 for ECDSA. -/
theorem secp_contained {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64} :
    Contained p (secpLibrary p encode sig) := by
  rintro s t ⟨k, at_, -, entry, -, needs⟩ ⟨-, effect⟩
  have effect := effect k at_
  have stack := entry.scratch.2
  cases k <;> refine .changes effect.1 ?_ <;> simp only [List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true]
  case verify => exact stack
  all_goals exact ⟨stack, needs.1⟩

/-- The functions of libsecp256k1 for x-only keys. -/
theorem xonly_contained {encode : Point → Vector UInt8 64} :
    Contained p (XOnly.library p encode) := by
  rintro s t ⟨k, entry, needs⟩ ⟨-, effect⟩
  refine .changes (effect k entry.pc).1 ?_
  have stack := entry.scratch.2
  cases k <;> simp only [XOnly.Service.writes, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true]
  case parse => exact ⟨stack, needs.2.1⟩
  case move => exact ⟨stack, needs.1⟩
  all_goals exact stack

/-- RIPEMD-160 and SHA-1. -/
theorem short_contained : Contained p (CoreShortHash.library p) := by
  rintro s t ⟨k, h, at_, -, ⟨-, -, -, stack⟩, -, -, object, needs⟩ ⟨-, effect⟩
  refine .changes (effect k h at_).1 ?_
  cases k <;> simp only [CoreShortHash.Service.writes, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true]
  case finalize => exact ⟨stack, object.1, needs.1.1⟩
  all_goals exact ⟨stack, object.1⟩

/-- `memcmp`. -/
theorem compare_contained : Contained p (compareLibrary p) :=
  fun _ _ ready reply => .changes reply.2.1 (List.forall_mem_singleton.mpr ready.2.1.2.2.2)

/-- The guard of a static variable. -/
theorem guard_contained : Contained p (guardLibrary p) :=
  fun _ _ _ reply x _ => congrFun reply.2.1 x

/-- The lookups in the signature cache. -/
theorem lookups_contained {seat : Core.CacheSeat} {known : Option (List UInt8 → Bool)}
    (idle : ∀ r ∈ seat.idle, Span p.writable r.1 r.2) :
    Contained p (CacheGet.lookups p seat known) := by
  cases known with
  | none => exact fun _ _ ready => ready.elim
  | some known =>
    exact fun _ _ ready reply => .changes reply.2.2 (List.forall_mem_cons.mpr
      ⟨ready.scratch.2, idle⟩)

/-- The exception runtime. -/
theorem throw_contained : Contained p (throwLibrary H F) := by
  rintro s t ⟨k, at_, entry, needs⟩ effect
  have effect := effect k at_
  have stack : ∀ r ∈ CoreSpend.throwScratch k s, Span p.writable r.1 r.2 :=
    List.forall_mem_singleton.mpr entry.scratch.2
  cases k with
  | length => exact .changes effect.2.1 stack
  | allocate => exact unused effect.2.kept stack
  | describe =>
    obtain ⟨-, -, write, -, -, -, -, -, ⟨n, small, size, -⟩, -⟩ := needs
    obtain ⟨rep, grant, -⟩ := effect.2 n small size
    exact unused grant.kept (List.forall_mem_cons.mpr ⟨write, stack⟩)
  | raise =>
    obtain ⟨⟨rep, n, error⟩, -, -, -, pad, g, caught, -⟩ := needs
    obtain ⟨-, mid, one, two⟩ := effect pad g rep n caught error
    have other : s.regs 10 ≠ rep := fun same => error.apart (s.regs 10)
      (by simp [Hits]) (by simp [Hits, same])
    exact (block error.live one.kept stack).trans
      (block (one.blocks _ _ error.object other) two.kept stack)
  | begin => exact unused effect.2.1.kept stack
  | finish => exact unused effect.2.kept stack

end BtcLean.Impl.ISA.RV64.Wide
