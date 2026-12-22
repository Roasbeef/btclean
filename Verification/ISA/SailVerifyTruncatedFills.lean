import SailVerifySequenceCalls

/-!
  # Paired RV64 returns with a fixed list of verifier fills

  A failed first read needs only the two resolved calls that clear
  the execution record. Record each destination, the original request
  and the deterministic service reply. All intervening instructions
  and the final return must retire with their exact states in Sail.

  Checked claims:
  * A checked verifier fill sequence followed by a checked return
    admits the same execution with paired client instructions.
  * This precise execution also satisfies the general paired run.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreTruncated

open BtcLean.Impl.Btcd.RiscV
open VerifySequencePool (Images permissions respond)
open VerifyWitness (fill)
open private CoreSequence.within from SailVerifySequencePath

set_option maxRecDepth 65536

variable {s t : State} {post : State → Prop} {targets : List Word}

/-- The only external transitions are the listed 32-byte zero fills,
in order. Every other step including RET is paired with Sail. -/
def ReturnsAfter (post : State → Prop) : List Word → State → Prop
  | [], s => PairedReturnIn permissions Images s post
  | dst :: more, s => ∃ entry back,
      Relation.ReflTransGen (PairedIn permissions Images) s entry ∧
      Memset.Request permissions fill entry ∧ entry.regs 10 = dst ∧
      respond entry = some back ∧ Memset.Filled entry back ∧ ReturnsAfter post more back

/-- The checked verifier run admits paired instruction retirement across
exactly its original fill destinations and through the public return. -/
theorem paired (loaded : Loaded permissions Images s.mem)
    (calls : Memset.Via permissions fill respond targets s t)
    (done : Returns permissions t post) : ReturnsAfter post targets s := by
  induction targets generalizing s with
  | nil =>
    obtain ⟨before, out, path, ret, last, result⟩ := Returns.prepend calls done
    refine paired_end_closed VerifySequencePool.ordinary CoreSequence.gap loaded
      ⟨before, out, path.mono CoreSequence.within, ret, ?_, result⟩
    obtain ⟨pc, op, n, dec, span, ok, edge⟩ := last
    exact ⟨pc, op, n, dec, span.mono CoreSequence.within.1, ok.mono CoreSequence.within, edge⟩
  | cons dst more ih =>
    obtain ⟨entry, back, path, req, arg, reply, filled, rest⟩ := calls
    have service : CoreSequence.External entry back := ⟨reply, .inr (.inr (.inl req))⟩
    have keeps := (CoreSequence.paired loaded ((CoreSequence.checked path).tail (.inr service))).1
    exact ⟨entry, back, paired_segment_closed VerifySequencePool.ordinary CoreSequence.gap
      loaded (path.mono CoreSequence.within) service.even, req, arg, reply, filled, ih keeps rest⟩

/-- Forgetting the destination list preserves the paired caller execution
and the same final return instruction and result. -/
theorem ReturnsAfter.run (h : ReturnsAfter post targets s) : CoreSequence.PairedRun s post := by
  induction targets generalizing s with
  | nil => exact ⟨s, .refl, h⟩
  | cons dst more ih =>
    obtain ⟨entry, back, path, req, _, reply, _, rest⟩ := h
    obtain ⟨last, tail, ret⟩ := ih rest
    have pairedPath : CoreSequence.PairedPath s entry :=
      Relation.ReflTransGen.mono (fun _ _ => Or.inl) _ _ path
    have service : CoreSequence.External entry back := ⟨reply, .inr (.inr (.inl req))⟩
    exact ⟨last, (pairedPath.tail (.inr service)).trans tail, ret⟩

set_option linter.hashCommand false in
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreTruncated.paired
set_option linter.hashCommand false in
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreTruncated.ReturnsAfter.run

end BtcLean.Impl.ISA.RV64.SailCheck.CoreTruncated
