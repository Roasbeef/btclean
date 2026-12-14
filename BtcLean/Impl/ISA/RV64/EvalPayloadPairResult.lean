import BtcLean.Impl.ISA.RV64.EvalPayloadPairLive

/-!
  # Both copied RV64 payloads survive reader cleanup

  The interpreter writes the optional Script status before the
  release. The release can destroy the reader without affecting
  either stack payload or the relocated headers.

  Checked claims:
  * Each stack slot still describes its original bytes and capacity.
  * Live reads outside the two frames and stack header agree with
    the caller's specified output writes.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (beforeMove bothArrays afterMove)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap out : Memory} {s t u v : State} {cap n k j : Nat}
  {token item : Script.Token} {op next : UInt8} {tail rest suffix bytes payload : List UInt8}

/-- The two stack items are in push order and the caller observes
the specified execution data and success status. -/
def PairResult (live : Word → Prop) (r : Nat → Word) (sp ptr array addr : Word)
    (bytes payload : List UInt8) (m out : Memory) : Prop :=
  Output.Header out (r 10) array (array + 48) (array + 48) ∧
  Output.Holds out array ptr (ptr + word bytes.length) bytes ∧
  Output.Holds out (array + 24) addr (addr + word payload.length) payload ∧
  Eval.Copy.Effects live r sp m out

private theorem itemAfter {keep : Word → Prop} {err : Word}
    (h : Output.Holds heap a ptr (ptr + word bytes.length) bytes)
    (entry : Span keep a 24) (storage : Span keep ptr bytes.length)
    (safe : err ≠ 0 → DisjointRead err 4 a 24 ∧ DisjointRead err 4 ptr bytes.length)
    (stable : Tokenizer.Keeps keep (clearError err heap) out) :
    Output.Holds out a ptr (ptr + word bytes.length) bytes := by
  refine ⟨h.1.after (fun i hi => (stable.read (entry.field i 8 hi)).trans
    (clearError_read (fun nz => (safe nz).1.field i 8 hi))), ?_⟩
  intro i hi
  refine (stable _ (storage.2 i hi)).trans (Eq.trans ?_ (h.2 i hi))
  have frame : Scan.Framed heap (clearError err heap) err 4 :=
    fun _ _ gap => clearError_read (fun _ => gap)
  by_cases nz : err = 0
  · rw [clearError, ite_eq_left nz]
  exact frame.byte (safe nz).2 hi

/-- Recording success and deleting the reader leave the relocated
array, both payloads and the external caller data intact. -/
theorem pairResultAfter
    (env : Eval.Copy.Inputs p live m r base sp guard canary)
    (reads : CopiedReads live r sp m heap)
    (pair : Pair heap (r 10) sp dest ptr array addr cap bytes payload)
    (data : Heap.Fresh live p.readable p.writable 0 0 ptr bytes.length)
    (reader : Heap.Fresh (withBuffer live ptr bytes.length) p.readable p.writable 0 0 dest cap)
    (larger : Heap.Fresh (beforeMove (appending live ptr dest bytes.length cap) fresh 1)
      p.readable p.writable 0 0 array 48)
    (last : Heap.Fresh (bothArrays (appending live ptr dest bytes.length cap) fresh array 1)
      p.readable p.writable 0 0 addr payload.length)
    (stable : Tokenizer.Keeps (retainedPair live sp ptr array addr bytes.length payload.length)
      (clearError (r 16) heap) out) :
    PairResult live r sp ptr array addr bytes payload m out := by
  obtain ⟨first, slots, second, _⟩ := pairStorage env.copy.frame data reader larger last
  have vec := pairPrior ptr array addr bytes.length payload.length env.copy.stackVec.1
    env.copy.stackVec.2.2.2.2
  obtain ⟨header, one, two, _⟩ := pair
  refine ⟨header.after (fun i hi => (stable.read (vec.field i 8 hi)).trans
    (clearError_read (fun nz => (env.reserved.status nz).2.field i 8 hi))),
    itemAfter one (by simpa using slots.field 0 24 (by decide)) first ?_ stable,
    itemAfter two (slots.field 24 24 (by decide)) second ?_ stable, ?_⟩
  · intro nz
    have h := (env.reserved.status nz).1
    have sep := larger.apart (StackCopy.beforeMove_prior (appendPrior _ _ _ _ h))
    exact ⟨by simpa using sep.flip.field 0 24 (by decide), (data.apart h).flip⟩
  · intro nz
    have h := StackCopy.beforeMove_prior (old := fresh) (count := 1)
      (appendPrior ptr dest bytes.length cap (env.reserved.status nz).1)
    exact ⟨(larger.apart h).flip.field 24 24 (by decide),
      (last.apart (h.mono fun _ hx => .inl hx)).flip⟩
  intro a k span child parent obj
  refine (stable.read (pairPrior _ _ _ _ _ span child)).trans ?_
  apply Numeric.sameClear
  intro i hi
  have fits : i + 1 ≤ k := hi
  have same := reads _ _ (span.field i 1 fits) (child.field i 1 fits)
    (parent.field i 1 fits) (obj.field i 1 fits)
  rw [readByte, readByte] at same
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

end BtcLean.Impl.ISA.RV64.Eval.Payload
