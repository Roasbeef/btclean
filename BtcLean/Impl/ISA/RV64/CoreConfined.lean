import BtcLean.Impl.ISA.RV64.BlindConfined
import BtcLean.Impl.ISA.RV64.CoreCompareLibrary
import BtcLean.Impl.ISA.RV64.CoreGuardLibrary
import BtcLean.Impl.ISA.RV64.CoreSecpLibrary
import BtcLean.Impl.ISA.RV64.CoreShaLibrary
import BtcLean.Impl.ISA.RV64.CoreShortHashLibrary
import BtcLean.Impl.ISA.RV64.XOnlyLibrary

/-!
  # Outside functions write only where their caller may write

  Checked claims:
  * Each reply that the contracts for hashing, for the curve, for memcmp and
    for the static guards allow changes only bytes that the caller may write.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Secp256k1 (Point)
open CoreSpend (SecpWritten secpLibrary secpLibrary_replies)

variable {p : Permissions} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64}

/-- SHA-256, memcpy and memset. -/
theorem sha_confined : (CoreSha.library p).Confined p.Keeps := by
  refine .of_all (fun _ => CoreSha.library_replies) fun s t ready reply => ?_
  obtain ⟨k, entry, needs⟩ := ready
  refine .of_changes (reply.2 k entry.pc).1 fun r mem => ?_
  have low := entry.scratch.2
  cases k <;> simp only [CoreSha.Service.needs, CoreSha.Receiver, CoreSha.Service.writes,
    List.mem_cons, List.not_mem_nil, or_false] at needs mem <;>
    rcases mem with rfl | rfl | rfl <;> tauto

/-- RIPEMD-160 and SHA-1. -/
theorem short_confined : (CoreShortHash.library p).Confined p.Keeps := by
  refine .of_all (fun _ => CoreShortHash.library_replies) fun s t ready reply => ?_
  obtain ⟨k, h, pc, -, ⟨-, -, -, low⟩, -, -, ⟨own, -⟩, needs⟩ := ready
  refine .of_changes (reply.2 k h pc).1 fun r mem => ?_
  cases k <;> simp only [CoreShortHash.Service.needs, CoreShortHash.Usable,
    CoreShortHash.Service.writes, List.mem_cons, List.not_mem_nil, or_false] at needs mem <;>
    rcases mem with rfl | rfl | rfl <;> tauto

/-- The functions for ECDSA signatures. -/
theorem secp_confined : (secpLibrary p encode pair).Confined p.Keeps := by
  refine .of_all (fun _ => secpLibrary_replies) fun s t ready reply => ?_
  obtain ⟨k, pc, -, entry, -, needs⟩ := ready
  have low := entry.scratch.2
  have effect := reply.2 k pc
  cases k <;> simp only [CoreSpend.SecpService.needs] at needs <;>
    refine .of_changes effect.1 fun r mem => ?_ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem <;>
    rcases mem with rfl | rfl <;> tauto

/-- The functions for x-only keys and memmove. -/
theorem xonly_confined : (XOnly.library p encode).Confined p.Keeps := by
  refine .of_all (fun _ => XOnly.library_replies) fun s t ready reply => ?_
  obtain ⟨k, entry, needs⟩ := ready
  have low := entry.scratch.2
  refine .of_changes (reply.2 k entry.pc).1 fun r mem => ?_
  cases k <;> simp only [XOnly.Service.needs, XOnly.Service.writes, List.mem_cons,
    List.not_mem_nil, or_false] at needs mem <;> rcases mem with rfl | rfl <;> tauto

/-- memcmp. -/
theorem compare_confined : (compareLibrary p).Confined p.Keeps :=
  .of_all (fun _ _ => compareLibrary_replies) fun _ _ ready reply =>
    .of_changes reply.2.1 (List.forall_mem_singleton.mpr ready.2.1.2.2.2)

/-- The function that a static object calls before its first use. -/
theorem guard_confined : (guardLibrary p).Confined p.Keeps :=
  .of_all (fun _ _ => guardLibrary_replies) fun _ _ _ reply x _ =>
    congrFun reply.2.1 x

end BtcLean.Impl.ISA.RV64
