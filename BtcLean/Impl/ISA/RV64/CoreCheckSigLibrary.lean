import BtcLean.Impl.ISA.RV64.CoreConfined
import BtcLean.Impl.ISA.LibraryJoin
import BtcLean.Impl.ISA.RV64.CoreSecpLibrary
import BtcLean.Impl.ISA.RV64.CoreShaLibrary
import BtcLean.Impl.ISA.RV64.CoreSlotLibrary

/-!
  # The outside functions of RV64 CHECKSIG as one library

  The storage functions, the SHA-256 functions and libsecp256k1 have
  separate contracts. The first two both describe memcpy. A reply that
  meets the storage contract also meets the other one, so one library
  meets all three.

  Checked claims:
  * The joined library covers every contract if the storage functions
    always answer.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word State)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1 (Point)

variable {p : Permissions} {H : Heap (Data p)} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {s t : State}

/-- The three contracts as one library. -/
def checkSigLibrary (p : Permissions) (H : Heap (Data p)) (encode : Point → Vector UInt8 64)
    (pair : Nat → Nat → Vector UInt8 64) : Library :=
  ((heapLibrary H).join (CoreSha.library p)).join (secpLibrary p encode pair)

/-- The bytes at the destination of a copy. -/
private theorem copied (done : Copied s t) :
    ShaReply.argument t.mem (s.regs 10) (s.regs 12) =
      ShaReply.argument s.mem (s.regs 11) (s.regs 12) := by
  simp only [ShaReply.argument]
  exact List.ofFn_inj.mpr (funext fun j => congrArg UInt8.ofBitVec (done.2.1 j j.isLt))

/-- A call that both contracts admit is a memcpy, and the storage contract
says enough about it. -/
private theorem shared (one : (heapLibrary H).ready s) (two : (CoreSha.library p).ready s)
    (reply : (heapLibrary H).reply s t) : (CoreSha.library p).reply s t := by
  obtain ⟨j, at_, -⟩ := one
  obtain ⟨k, entry, -⟩ := two
  have same := at_.symm.trans entry.pc
  obtain ⟨rfl, rfl⟩ : j = .copy ∧ k = .copy := by
    revert same
    cases j <;> cases k <;> decide
  have done : Copied s t := reply.2 .copy at_
  refine ⟨reply.1, fun i pc => ?_⟩
  obtain rfl := CoreSha.Service.base_inj (entry.pc.symm.trans pc)
  exact ⟨done.1.mono (by simp [heapScratch, CoreSha.Service.writes]), copied done, done.2.2⟩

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
      (checkSigLibrary p H encode pair).Covers (secpLibrary p encode pair) := by
  refine ⟨Library.join_left (fun s one => ?_) fun _ => heap_secp,
    Library.join_left (fun s two => ?_) fun _ => sha_secp,
    Library.join_right (.refl fun _ => secpLibrary_replies) fun _ one two =>
      two.elim (fun heap => heap_secp heap one) fun sha => sha_secp sha one⟩
  · obtain ⟨t, reply⟩ := live s one
    exact ⟨.inl one, ⟨t, fun _ => reply, fun two => shared one two reply⟩, fun _ both => both.1 one⟩
  · refine ⟨.inr two, ?_, fun _ both => both.2 two⟩
    by_cases one : (heapLibrary H).ready s
    · obtain ⟨t, reply⟩ := live s one
      exact ⟨t, fun _ => reply, fun _ => shared one two reply⟩
    · obtain ⟨t, reply⟩ := CoreSha.library_replies two
      exact ⟨t, fun other => absurd other one, fun _ => reply⟩

/-- Each call has a reply that changes only writable bytes, if the storage
functions have such replies. -/
theorem checkSigLibrary_confined (heap : (heapLibrary H).Confined p.Keeps) :
    (checkSigLibrary p H encode pair).Confined p.Keeps :=
  (heap.join sha_confined fun _ _ => shared).join secp_confined fun _ _ one two =>
    absurd two (one.elim heap_secp sha_secp)

end BtcLean.Impl.ISA.RV64.CoreSpend
