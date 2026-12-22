import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupAdvance

/-!
  # One complete iteration of the two-slot P2SH backup

  The verifier clears the active header, allocates the measured
  payload, fills the header and copies the bytes. The proof starts
  before the clear, so that every source read is justified against
  the previous iteration's memory.

  Checked claims:
  * A reached pending request leads through one verified allocation and transfer.
  * The item in the new array agrees with the original slot and data.
  * The caller's saved count and all earlier allocations are preserved.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

/-- A single iteration records the checked allocation, dispatch,
copy and advancement from its own original vector position. -/
def Iteration (second : Bool) (ptr : Word) (bytes : List UInt8) (b u : State) : Prop :=
  ∃ c r s t, Pending second bytes.length b c ∧
    Granted 1342 (buffer second) bytes.length c r ∧
    CheckedTrace permissions r s ∧ Ready second ptr bytes.length s ∧
    Copied second ptr bytes.length s t ∧ CheckedTrace permissions t u ∧
    Advanced second bytes u ∧ Kept second b.mem u.mem

variable {bytes : List UInt8}

/-- An actual pending request for either nonempty slot reaches
the correct continuation with every measured byte copied. -/
theorem Pending.finish (pending : Pending second bytes.length b c)
    (pos : 0 < bytes.length) (small : bytes.length ≤ 520)
    (item : Output.Holds b.mem (source second) ptr (ptr + word bytes.length) bytes)
    (read : UserSpan permissions.readable ptr bytes.length)
    (span : Span (occupied vector) ptr bytes.length)
    (gap : DisjointRead (sp + 1864#64) 8 ptr bytes.length)
    (stop : readLE b.mem (sp + 1904#64) 8 = Core.SequencePool.headers 2 + 48)
    (supply : Supply b.mem 2)
    (code : Mapped coreAMD64VerifyScriptBase verdictCode b.mem)
    (ex : UserSpan permissions.executable coreAMD64VerifyScriptBase verdictCode.size) :
    ∃ u, Iteration second ptr bytes b u := by
  have reply := payload pending.call pos small pending.slots.2.1
  obtain ⟨s, setup, ready, kept⟩ := pending.ready pos small reply item.1 code ex
  have counter := supply.path pending.path
  rw [← reply.memory] at counter
  have text := kept.prior.mapped (initial (held (by decide +kernel)))
    (separate (by decide) (by decide +kernel) (by decide)) code
  have endAt := (kept.prior _ _ (initial (held (by decide)))
    (separate (by decide) (by decide) (by decide))).trans stop
  have values : ∀ i, ∀ hi : i < bytes.length, s.mem (ptr + word i) = bytes[i].toBitVec :=
    fun i hi => (kept.prior.byte span gap hi).trans (item.2 i hi)
  have moved : ∃ t, Copied second ptr bytes.length s t := by
    by_cases single : bytes.length = 1
    · rw [single] at ready read span ⊢
      exact ready.inlineCopy text ex read span
    exact ready.bulkCopy text ex read span gap (by omega) small (counter.path setup)
  obtain ⟨t, copied⟩ := moved
  obtain ⟨u, last, done, writes⟩ := copied.advance ready text ex small values endAt
  exact ⟨u, c, _, s, t, pending, reply, setup, ready, copied, last, done, kept.trans writes⟩

/-- The resulting slot and the protected reads belong to the same iteration. -/
theorem Iteration.done (h : Iteration second ptr bytes b u) :
    Advanced second bytes u ∧ Kept second b.mem u.mem := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, result⟩ := h
  exact result

/-- The original counter and import survive every step in either copy route. -/
theorem Iteration.supply (h : Iteration second ptr bytes b u) (start : Supply b.mem 2) :
    Supply u.mem 2 := by
  have keep := h.done.2.prior
  obtain ⟨count, code, ex, read, link, valid⟩ := start
  have privateByte : Span (occupied vector) tag 8 := by
    apply RV64.EngineWitness.interval (by decide)
    intro x lower _
    exact .inr (le_trans (by decide : 0x4581000 ≤ tag.toNat) lower)
  refine ⟨?_, keep.mapped (initial (held (by decide +kernel)))
    (separate (by decide) (by decide +kernel) (by decide)) code, ex, read, ?_, valid⟩
  · rw [issued, keep _ _ privateByte (separate (by decide) (by decide) (by decide))]
    exact count
  exact (keep _ _ (initial (held (by decide)))
    (separate (by decide) (by decide) (by decide))).trans link

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
