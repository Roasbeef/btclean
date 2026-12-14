import BtcLean.Impl.ISA.RV64.StackCopyGrowData

/-!
  # Copying a payload after RV64 stack growth

  The second allocation protects the previous headers as well as the
  entire new array. Only the new slot can change during construction.
  The payload is copied into its own fresh storage.

  Checked claims:
  * The linked constructor checks the source length again and copies
    one byte inline or reaches the resolved memmove for a longer item.
  * Both branches preserve the saved caller, the live source and all
    previous stack slots.
  * The new header has a fresh allocation matching the payload length, with
    the end pointer still at the start until publication.
-/

namespace BtcLean.Impl.ISA.RV64.StackCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Payload (withBuffer bufferLive freshPrior)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 8192

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base sp guard canary old dest buf ptr : Word} {count n cap : Nat}
  {m heap : Memory} {r regs : Nat → Word} {s t : State} {bytes : List UInt8}

variable {bias fn : Word}

/-- The larger array must survive the resolved copy if there are
at least two bytes to move. Both stub and jump slot stay mapped. -/
def GrowthBulk (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp old : Word) (count n : Nat) (m : Memory) : Prop :=
  1 < n → Memmove.Resolved p bias fn m ∧
    Span live (bias + coreRV64MemmovePLTBase) coreRV64MemmovePLT.size ∧
    DisjointRead sp 112 (bias + coreRV64MemmovePLTBase) coreRV64MemmovePLT.size ∧
    Span live (bias + coreRV64MemmoveSlot) 8 ∧
    DisjointRead sp 112 (bias + coreRV64MemmoveSlot) 8 ∧
    ∀ dest, Heap.Fresh (beforeMove live old count) p.readable p.writable 0 0 dest (48 * count) →
      Memmove.Runtime p (bothArrays live old dest count) fn response

/-- The two allocations and the inline or library copy reach the
same continuation with the new slot ready for publication. -/
def CopiedGrowth (live : Word → Prop) (base sp guard old dest ptr : Word)
    (count : Nat) (r : Nat → Word) (m : Memory) (bytes : List UInt8) (t : State) : Prop :=
  let slot := dest + word (24 * count)
  t.pc = base + 196 ∧
  CopyingAt sp guard old (old + word (24 * count)) (word (2 * count))
    dest slot ptr bytes.length r t.regs ∧
  Output.Header t.mem slot ptr ptr (ptr + word bytes.length) ∧
  (∀ i, ∀ hi : i < bytes.length, t.mem (ptr + word i) = bytes[i].toBitVec) ∧
  Heap.Preserved (beforeMove live old count) sp 112 m t.mem

/-- The linked constructor copies precisely the source bytes with
a fresh header at the end of the relocated range. -/
theorem copyLarger
    (env : GrowthInputs p live m r (bias + coreRV64StackCopyBase) sp guard canary old count)
    (payload : Output.Holds m (r 12) buf (buf + word cap) bytes)
    (src : Span live buf bytes.length) (read : Span p.readable buf bytes.length)
    (gap : DisjointRead sp 112 buf bytes.length)
    (pos : 0 < bytes.length) (bound : bytes.length ≤ 520)
    (array : Heap.Fresh (beforeMove live old count) p.readable p.writable 0 0 dest (48 * count))
    (storage : Heap.Fresh (bothArrays live old dest count) p.readable p.writable 0 0 ptr
      bytes.length)
    (held : AcquiredAt sp guard old (old + word (24 * count)) (word (2 * count)) dest
      (dest + word (24 * count)) bytes.length r regs) (addr : regs 10 = ptr)
    (saved : Saved heap sp canary r)
    (kept : Heap.Preserved (beforeMove live old count) sp 112 m heap)
    (lib : GrowthBulk p live response bias fn sp old count bytes.length m) :
    ∃ t, ViaCopy p (bothArrays live old dest count) response (bias + coreRV64StackCopyBase)
        fn sp buf ptr bytes.length ⟨bias + coreRV64StackCopyBase + 152, regs, heap⟩ t ∧
      Saved t.mem sp canary r ∧
      CopiedGrowth live (bias + coreRV64StackCopyBase) sp guard old dest ptr count r m bytes t := by
  have source := env.sourceAfter payload src gap kept
  have prior : Heap.Preserved live sp 112 m heap :=
    fun _ _ h away => kept _ _ (beforeMove_prior h) away
  have srcLive : Span (beforeMove live old count) buf bytes.length := beforeMove_prior src
  have both : Span (bothArrays live old dest count) buf bytes.length :=
    srcLive.mono (fun _ h => .inl h)
  obtain ⟨write, aligned⟩ := growthSlot array env.depth.1
  obtain ⟨site, path, args⟩ :=
    copyDataAt (env.code.after prior).mapped read storage.2.1 (storage.apart both)
      env.source.2.1 env.source.2.2.1 write aligned source.1.2.1 source.1.1 pos bound held addr
      env.exec
  have fits : 24 * count + 24 ≤ 48 * count := by have := env.depth.1; omega
  have resolved : 1 < bytes.length → Memmove.Resolved p bias fn site.mem ∧
      Memmove.Runtime p (bothArrays live old dest count) fn response := by
    intro many
    obtain ⟨⟨image, ex, slot, value, bit⟩, code, away, span, safe, run⟩ := lib many
    have apart := (array.apart (beforeMove_prior span)).storeField _ _ fits
    refine ⟨⟨path.mapped (prior.mapped code away image) ex.2, ex, slot, ?_, bit⟩, run dest array⟩
    have branch := args.2
    rw [ite_eq_right (by omega)] at branch
    rw [branch.2.2.2.2.2, prepared_frame _ _ _ _ _ _ apart, prior _ _ span safe, value]
  obtain ⟨t, via, pc, state, stable, copied⟩ :=
    transferAt path args env.exec.1 env.caller.2.2 pos bound read both storage.2.1
      storage.1.2.2 resolved
  have same (a : Word) (k : Nat) (span : Span (beforeMove live old count) a k) :
      readLE t.mem a k = readLE heap a k :=
    (stable.read (span.mono (fun _ h => .inl h))).trans
      (prepared_frame _ _ _ _ _ _ ((array.apart span).storeField _ _ fits))
  refine ⟨t, via, ?_, pc, state, ?_, ?_, fun a k span safe =>
    (same a k span).trans (kept a k span safe)⟩
  · have wordAt (off : Word) (hi : off.toNat + 8 ≤ 112) :
        readLE t.mem (sp + off) 8 = readLE heap (sp + off) 8 :=
      same _ _ (beforeMove_prior (by simpa using env.frame.1.field off.toNat 8 hi))
    simp (disch := decide) only [Saved, wordAt]
    exact saved
  · exact (prepared_header heap _ _ _).after fun i hi =>
      stable.read (((bufferLive array).field _ _ fits).field i 8 hi)
  · intro i hi
    exact (copied i hi).trans (((prepared_frame _ _ _ _).byte
      ((array.apart srcLive).storeField _ _ fits) hi).trans (source.2 i hi))

end BtcLean.Impl.ISA.RV64.StackCopy
