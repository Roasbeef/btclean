import BtcLean.Impl.ISA.RV64.EngineWitnessFlagLinks

/-!
  # The RV64 flagged hash handler returns to Step

  The SHA-256, RIPEMD-160 Write and Sum services read the selected
  input and can each choose different lower-stack contents. The
  linked wrappers publish their result above the two original slots.

  Checked claims:
  * Every choice of the three scratch memories returns to Step with
    nil error and HASH160 of the second item in the third slot.
  * The published stack and the constructor fields remain readable.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature key : Script.Token}
  {m : Memory} {s u : State}

/-- The reached SHA-256 request, explicit service calls and checked
wrapper returns publish the original key's HASH160 and resume Step. -/
structure ReturnedHash (m : Memory) (sig hash : List UInt8) (signature key : Script.Token)
    (s u : State) (first second third : Memory) (z : State) : Prop where
  /-- The original constructor and Execute path supplied the SHA input. -/
  start : ReachedSha m sig hash signature key s u
  /-- All three services and the checked instructions use a single sequence of states. -/
  path : ∃ back t w v a out mid ret post, shaReply first u = some back ∧
    WriteAt m sig signature key u back t w ∧ writeReply second w = some v ∧
    AfterWrite m sig signature key u w v ∧ SumAt m sig signature key u v a ∧
    sumReply third a = some out ∧ AfterSum m sig signature key u a out ∧
    AfterRipemd m sig signature key out mid ∧ AfterHash m sig signature key mid ret ∧
    PlacedHash ret post ∧ HashReturns post z
  /-- The handler published the digest above the original signature and key. -/
  stack : PublishedStack m z.mem sig signature key
  /-- The nested calls and publication preserve the higher frame and fixed fields. -/
  held : HashKept u.mem z.mem
  /-- Both constructor objects keep their fixed fields. -/
  fixed : LockFields (window 0) (window 1) s.mem z.mem

/-- On every choice of service scratch memories, the hash opcode
returns to the original Step with nil error and the computed digest. -/
theorem ReachedSha.finishHash (run : ReachedSha m sig hash signature key s u)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (first second third : Memory) :
    ∃ z, ReturnedHash m sig hash signature key s u first second third z := by
  obtain ⟨back, reply, returned⟩ := run.serve first
  obtain ⟨t, call⟩ := returned.arrive (ripemdCodeIn ok) (DigestLayout.guardIn ok)
  obtain ⟨w, write⟩ := call.toWrite
  obtain ⟨v, yes, after⟩ := write.finish second
  obtain ⟨a, enter⟩ := after.toSum
  obtain ⟨out, sum, done⟩ := enter.finish third
  obtain ⟨mid, resumed⟩ := done.leave enter (run.returnLinks write after enter done)
  obtain ⟨ret, hashed⟩ := resumed.leave (DigestLayout.codeIn ok 35 rfl (by decide +kernel))
  obtain ⟨post, path, pc, top, g, change⟩ := hashed.place (DigestLayout.setupIn ok).1
  have placed : PlacedHash ret post := ⟨path, pc, top, g, change⟩
  have stack := change.stack hashed
  have held := placed.higher write after enter done resumed hashed
  obtain ⟨z, finished⟩ := placed.leave stack
    (DigestLayout.codeIn ok 35 rfl (by decide +kernel))
    (DigestLayout.reloadIn ok 37 rfl (text 30 rfl (by decide +kernel)))
    (DigestLayout.reloadIn ok 26 rfl (text 24 rfl (by decide +kernel)))
    ((held.read _ _ (by decide) (by decide) (by decide)).trans run.links.2)
  have same := finished.2.2.2.2.2.2
  refine ⟨z, run, ⟨back, t, w, v, a, out, mid, ret, post, reply, write, yes, after, enter,
    sum, done, resumed, hashed, placed, finished⟩, same.symm ▸ stack, same.symm ▸ held, ?_⟩
  rw [same]
  intro ptr n read
  have fixed : FixedRead (window 0) (window 1) ptr n := .inl read
  refine (held _ _ (fixedSpan fixed) (fixed.apart ?_ ?_) fixed.away.2.2.1).trans
    (run.fixed _ _ read)
  all_goals exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
