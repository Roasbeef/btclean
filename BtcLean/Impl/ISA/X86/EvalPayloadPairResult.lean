import BtcLean.Impl.ISA.X86.EvalPayloadPairLive

/-!
  # Two x86-64 stack items surviving the final reader release

  The final interpreter path increments the opcode position, reports
  success and calls sized delete. Its call link occupies eight bytes
  below the interpreter frame. Neither stack item overlaps those writes.

  Checked claims:
  * Both headers and their exact payload bytes survive cleanup.
  * Live external reads outside both frames and the stack object
    agree with the specified initialization and success writes.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackCopy (DataAllocation afterMove)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base bias fn sp low fs err ret data stop canary cursor a : Word}
  {buf fresh ptr dest array address : Word} {op next : UInt8} {token item : Script.Token}
  {tail rest bytes payload : List UInt8} {n k j cap : Nat} {s t u v w : State}
  {response : State → Option State}

/-- The caller observes a full stack of two separate payloads and
the specified changes to execution data and optional status. -/
def PairResult (live : Word → Prop) (r : Nat → Word) (sp low err ptr array address : Word)
    (bytes payload : List UInt8) (m out : Memory) : Prop :=
  Output.Header out (r 7) array (array + 48) (array + 48) ∧
  Output.Holds out array ptr (ptr + word bytes.length) bytes ∧
  Output.Holds out (array + 24) address (address + word payload.length) payload ∧
  Numeric.Effects live r low sp err m out

private theorem keepItem {protect : Word → Prop}
    (item : Output.Holds heap a ptr (ptr + word bytes.length) bytes)
    (entry : Span protect a 24) (data : Span protect ptr bytes.length)
    (link : Span live (sp - 8) 8) (count : Span live (sp + 108#64) 4)
    (status : err ≠ 0 → Span live err 4)
    (separate : ∀ x j, Span live x j →
      DisjointRead x j a 24 ∧ DisjointRead x j ptr bytes.length)
    (stable : Heap.Preserved protect (sp - 8) 8 (reportSuccess (increment heap sp) err) out) :
    Output.Holds out a ptr (ptr + word bytes.length) bytes := by
  obtain ⟨head, payload⟩ := separate _ _ link
  obtain ⟨index, gap⟩ := separate _ _ count
  refine ⟨item.1.after (fun i hi =>
    (stable _ _ (entry.field i 8 hi) (head.field i 8 hi)).trans
      (final_read (index.field i 8 hi) (fun h => (separate _ _ (status h)).1.field i 8 hi))), ?_⟩
  intro i hi
  have fits : i + 1 ≤ bytes.length := hi
  have same := (stable _ _ (data.field i 1 fits) (payload.field i 1 fits)).trans
    (final_read (gap.field i 1 fits) fun h => (separate _ _ (status h)).2.field i 1 fits)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at same
  apply Eq.trans _ (item.2 i hi)
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- The checked successful cleanup leaves the installed array and
both independent payload copies at their original addresses. -/
theorem Installed.pairResult
    (state : Installed p live base sp low fs err ret stop cursor dest ptr array address
      cap r bytes item m w)
    (env : Inputs p live m r base sp low fs err canary data k)
    (first : DataAllocation live p ptr bytes.length)
    (reader : DataAllocation (withBuffer live ptr bytes.length) p dest cap)
    (larger : DataAllocation (keeping live ptr dest bytes.length cap) p array 48)
    (second : DataAllocation (withBuffer (keeping live ptr dest bytes.length cap) array 48)
      p address item.data.length)
    (stable : Heap.Preserved (retainedPair live low ptr array address bytes.length item.data.length)
      (sp - 8) 8 (reportSuccess (increment w.mem sp) err) out) :
    PairResult live r sp low err ptr array address bytes item.data m out := by
  have res := env.reserved
  have copy := env.copy
  have count := res.frame.field 108 4 (by decide)
  have link : Span live (sp - 8) 8 := by
    rw [linkAt copy.depth]
    exact copy.frame.field 112 8 (by decide)
  have status := fun h => (res.status h).1
  have frame : Span live (low + 16) 112 := by
    simpa using copy.frame.field 0 112 (by decide)
  obtain ⟨one, slots, two, _⟩ := pairStorage frame first reader larger second
  have same {a : Word} {j : Nat} (span : Span live a j) (gap : DisjointRead low 136 a j) :
      readLE out a j = readLE (reportSuccess (increment w.mem sp) err) a j :=
    stable _ _ (pairPrior _ _ _ _ _ span (gap.storeField 16 112 (by decide)))
      (linkAway copy.depth gap)
  refine ⟨state.header.after ?_, keepItem state.first
    (by simpa using slots.field 0 24 (by decide)) one link count status ?_ stable,
    keepItem state.second (slots.field 24 24 (by decide)) two link count status ?_ stable, ?_⟩
  · intro i hi
    exact (same (copy.output.1.field i 8 hi) (copy.output.2.2.2.field i 8 hi)).trans
      (final_read ((res.away.flip.storeField 108 4 (by decide)).field i 8 hi)
        fun h => (res.status h).2.field i 8 hi)
  · intro x j h
    have span : Span (keeping live ptr dest bytes.length cap) x j :=
      h.mono fun _ hx => .inl (.inl hx)
    exact ⟨by simpa using (larger.apart span).flip.field 0 24 (by decide),
      (first.apart h).flip⟩
  · intro x j h
    have span : Span (keeping live ptr dest bytes.length cap) x j :=
      h.mono fun _ hx => .inl (.inl hx)
    exact ⟨(larger.apart span).flip.field 24 24 (by decide),
      (second.apart (span.mono fun _ hx => .inl hx)).flip⟩
  intro a j span gap parent away
  rw [same span gap]
  apply Numeric.sameClear
  intro i hi
  have fits : i + 1 ≤ j := hi
  have above := parent.field i 1 fits
  have eq : readLE (increment w.mem sp) (a + word i) 1 =
      readLE (pending err (r 9) m) (a + word i) 1 := by
    rw [increment, (above.storeField 108 4 (by decide)).read_store]
    exact state.prior _ _ ⟨span.field i 1 fits, gap.field i 1 fits, away.field i 1 fits⟩ above
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Eval.Payload
