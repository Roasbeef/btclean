import BtcLean.Impl.ISA.RV64.EngineWitnessHashStep

/-!
  # Fixed RV64 caller fields across HASH160

  Checked claims:
  * The actual hash call preserves the selected engine and both
    script headers for all three independent scratch memories.
  * On return to Step the separator remains zero. The transaction
    words still point into the original caller's storage.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {m heap : Memory} {z a s t u v w out : State} {x : Word} {n : Nat}

open BtcLean.Impl.ISA.Scan (Framed)

/-- Protected reads through the hash frame cover the fixed engine fields,
the reset separator and both script headers. -/
theorem FromConstructor.throughHash {next : Memory} (start : FromConstructor m i sig h heap)
    (kept : HashKept heap next) : FromConstructor m i sig h next := by
  apply start.after
  intro a k read
  refine kept _ _ (fixedSpan read) (read.apart ?_ ?_) read.away.2.2.1
  all_goals exact separate (by decide) (by decide) (by decide)

/-- SHA-256 receives the actual key slice with the fixed fields unchanged. -/
theorem shaHolding (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    ∃ u, ShaAt m i sig h signature key u ∧ FromConstructor m i sig h u.mem := by
  obtain ⟨t, entered, held⟩ := hashHolding valid fit unlock size ok
  obtain ⟨u, sha, frame⟩ := entered.shaFramed (DigestLayout.guardIn ok)
    (DigestLayout.codeIn ok 19 rfl (by decide +kernel))
    (DigestLayout.codeIn ok 15 rfl (by decide +kernel))
  exact ⟨u, sha, held.throughHash (.stack frame (by decide) (by decide))⟩

/-- The same hash responses which put the key digest in slot three
and return to Step also preserve the selected constructor's fields. -/
theorem hashStepHolding (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    HashThroughIn m i sig h signature key fun c =>
      ∃ z, AfterPublication m i sig h signature key c z ∧ FromConstructor m i sig h z.mem := by
  obtain ⟨u, run, fixed⟩ := shaHolding valid fit unlock size ok
  have req := run.request
  refine ⟨u, run, req, ?_⟩
  intro first
  obtain ⟨back, reply, answer⟩ := req.serve first
  obtain ⟨t, ripemd⟩ := (run.finish answer).arrive (ripemdCodeIn ok) (DigestLayout.guardIn ok)
  obtain ⟨w, write⟩ := ripemd.toWrite
  refine ⟨back, t, w, reply, write, ?_⟩
  intro second
  obtain ⟨v, yes, after⟩ := write.finish second
  obtain ⟨s, enter⟩ := after.toSum
  refine ⟨v, s, yes, after, enter, ?_⟩
  intro third
  obtain ⟨out, sumReply, sum⟩ := enter.finish third
  obtain ⟨a, left⟩ := sum.leave enter (sum.links run write after enter)
  obtain ⟨b, right⟩ := left.leave (DigestLayout.codeIn ok 35 rfl (by decide +kernel))
  obtain ⟨c, path, pc, top, g, change⟩ := right.place (DigestLayout.setupIn ok).1
  have place : PlacedHash b c := ⟨path, pc, top, g, change⟩
  have stack := change.stack right
  have live := place.higher write after enter sum left right
  obtain ⟨q, start, kept⟩ := run.origin
  obtain ⟨z, done⟩ := place.toStep start (kept.trans live) stack size ok
  refine ⟨out, a, b, c, sumReply, sum, left, right, place, stack, z, done, ?_⟩
  rw [done.1.2.2.2.2.2.2]
  exact fixed.throughHash live

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
