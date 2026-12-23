import BtcLean.Impl.ISA.RV64.EngineWitnessPushSha
import BtcLean.Impl.ISA.RV64.EngineWitnessZeroKeyShaReply
import BtcLean.Impl.ISA.RV64.EngineWitnessZeroKeyDup

/-!
  # The RV64 hash entry on an empty public key

  The measured argument distinguishes OP_0 from a length-prefixed
  empty push. Neither requires a readable source byte.

  Checked claims:
  * The trampoline forwards the original slice and zero length.
  * The saved links, live slots, writable stack and return area
    satisfy the empty-input service on the reached state.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature : Script.Token} {op : UInt8}
  {m : Memory} {s t v w y u : State}

/-- The selected handler has reached SHA-256 with an empty key,
the original caller frame and both live unlocking items. -/
structure ReachedZeroKeySha (m : Memory) (sig hash : List UInt8) (signature : Script.Token)
    (op : UInt8)
    (s u : State) : Prop where
  /-- The flagged handler and the checked prologue reach this exact state. -/
  path : ∃ t v w y, EnteredHash m sig hash signature ⟨op, []⟩ s t v w y ∧
    ShaCall sig signature ⟨op, []⟩ y u
  /-- The entry, return link, mapped code and access permissions are established. -/
  request : ZeroKeyShaRequest u
  /-- The engine, both original items and the fresh result buffer remain available. -/
  data : HashLive m u.mem sig signature ⟨op, []⟩
  /-- The original constructor fields survive every step to the primitive. -/
  fixed : LockFields (window 0) (window 1) s.mem u.mem

/-- The measured SHA-256 request has the original empty key slice
and all permissions for the return area and scratch region. -/
theorem EnteredHash.shaZeroKey
    (run : EnteredHash m sig hash signature ⟨op, []⟩ s t v w y)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash))) :
    ∃ u, ReachedZeroKeySha m sig hash signature op s u := by
  obtain ⟨u, call⟩ := run.toSha ok
  have writes : Scan.Framed y.mem u.mem (hashBase old) 296 := by
    rw [call.memory]
    exact shaStores_framed _ _ _ _
  have data := run.data.after writes
  have code := DigestLayout.codeIn (a := btcdRV64Sha256Base) (bytes := btcdRV64Sha256)
    ok 15 rfl (by decide +kernel)
  have zero : u.regs 11 = 0 := call.len
  refine ⟨u, ⟨t, v, w, y, run, call⟩, ?_, data, ?_⟩
  · refine ⟨call.pc, call.link, call.stack, call.thread, code.after data.kept, zero, ?_,
      writable (by decide) (by decide), ?_, ?_⟩
    · rw [zero]
      exact ⟨(u.regs 10).isLt.le, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
    · rw [call.stack]
      exact writable (by decide) (by decide)
    rw [zero]
    intro j hj
    exact False.elim (Nat.not_lt_zero j hj)
  intro a n read
  refine (writes _ _ (read.apart separateHash ?_)).trans (run.fixed.1 a n read)
  exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
