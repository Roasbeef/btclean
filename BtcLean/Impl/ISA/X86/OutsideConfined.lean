import BtcLean.Impl.ISA.RV64.Unwritten
import BtcLean.Impl.ISA.X86.BlindConfined
import BtcLean.Impl.ISA.X86.CompareLibrary
import BtcLean.Impl.ISA.X86.CoreShaLibrary
import BtcLean.Impl.ISA.X86.CoreShortHashLibrary
import BtcLean.Impl.ISA.X86.SecpLibrary
import BtcLean.Impl.ISA.X86.XOnlyLibrary

/-!
  # Outside functions write only where their caller may write on x86-64

  Checked claims:
  * Each reply that the contracts for hashing, for the curve and for memcmp
    allow changes only bytes that the caller may write.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Memory Word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Secp256k1 (Point)

variable {p : Permissions} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {m heap : Memory} {rs : List (Word × Nat)}

/-- Changes of ranges that the caller may write. -/
private theorem of_changes (keep : Changes rs m heap)
    (own : ∀ r ∈ rs, UserSpan p.writable r.1 r.2) : p.Unwritten m heap :=
  .of_changes keep fun r mem => ⟨(own r mem).1, fun i lt => ((own r mem).2 i lt).2⟩

/-- SHA-256. -/
theorem sha_confined : (CoreSha.library p).Confined (OwnWrites p) := by
  refine .of_all (fun _ => CoreSha.library_replies) fun s t ready reply => ?_
  obtain ⟨k, entry, needs⟩ := ready
  refine of_changes (reply.2 k entry.pc).1 fun r mem => ?_
  have low := entry.scratch.2
  have own := entry.receiver.2.1
  cases k <;> simp only [CoreSha.Service.needs, CoreSha.Service.writes, List.mem_cons,
    List.not_mem_nil, or_false] at needs mem <;> rcases mem with rfl | rfl | rfl <;> tauto

/-- RIPEMD-160 and SHA-1. -/
theorem short_confined : (CoreShortHash.library p).Confined (OwnWrites p) := by
  refine .of_all (fun _ => CoreShortHash.library_replies) fun s t ready reply => ?_
  obtain ⟨k, h, pc, ⟨-, -, -, -, low⟩, -, -, ⟨own, -⟩, needs⟩ := ready
  refine of_changes (reply.2 k h pc).1 fun r mem => ?_
  cases k <;> simp only [CoreShortHash.Service.needs, CoreShortHash.Usable,
    CoreShortHash.Service.writes, List.mem_cons, List.not_mem_nil, or_false] at needs mem <;>
    rcases mem with rfl | rfl | rfl <;> tauto

/-- The functions for ECDSA signatures. -/
theorem secp_confined : (secpLibrary p encode pair).Confined (OwnWrites p) := by
  refine .of_all (fun _ => secpLibrary_replies) fun s t ready reply => ?_
  obtain ⟨k, pc, -, ⟨-, -, -, -, low⟩, -, needs⟩ := ready
  have effect := reply.2 k pc
  cases k <;> simp only [SecpService.needs] at needs <;>
    refine of_changes effect.1 fun r mem => ?_ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem <;>
    rcases mem with rfl | rfl <;> tauto

/-- The functions for x-only keys and memmove. -/
theorem xonly_confined : (XOnly.library p encode).Confined (OwnWrites p) := by
  refine .of_all (fun _ => XOnly.library_replies) fun s t ready reply => ?_
  obtain ⟨k, pc, -, ⟨-, -, -, -, low⟩, needs⟩ := ready
  refine of_changes (reply.2 k pc).1 fun r mem => ?_
  cases k <;> simp only [XOnly.Service.needs, XOnly.Service.writes, List.mem_cons,
    List.not_mem_nil, or_false] at needs mem <;> rcases mem with rfl | rfl <;> tauto

/-- memcmp. -/
theorem compare_confined : (compareLibrary p).Confined (OwnWrites p) :=
  .of_all (fun _ _ => compareLibrary_replies) fun _ _ ready reply =>
    of_changes reply.2.1 (List.forall_mem_singleton.mpr ready.2.1.scratch.2)

end BtcLean.Impl.ISA.X86
