import BtcLean.Impl.ISA.X86.EvalDupMove

/-!
  # The copied x86-64 OP_DUP payload

  A fresh destination receives the bytes of the inherited vector.
  The header end is still at the start until the next checked store.

  Checked claims:
  * The transfer retains the original slot, caller and handler.
  * Its destination agrees byte for byte with the inherited item.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {count : Nat} {p : Permissions} {m heap out : Memory} {r regs : Nat → Word} {f : Flags}
  {base bias fn sp low fs err ret data stop canary old ptr buf array fresh : Word}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {bytes : List UInt8} {n : Nat}

variable {stack script a : Word} {k : Nat} {start mid moved back : State}

open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open StackCopy (DataAllocation beforeMove)
open Payload (above textAway linkAt)
open Payload.Sequence (spareKept keepSpan)

open Payload (SpareKept spareLink bufferLive)

/-- The first call allocates a temporary. A bulk transfer adds a
single memmove call. The checked suffix may include publication. -/
def ViaTemporary (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp old buf ptr : Word) (n : Nat) (s t : State) (count : Nat := 1) : Prop :=
  ∃ mid back, Allocated p live response bias sp old ptr n s mid count ∧
    ViaCopy p live response bias fn sp old buf ptr n mid back count ∧ CheckedTrace p back t

/-- Remaining checked instructions extend the same two call records. -/
theorem ViaTemporary.append
    (h : ViaTemporary p live response bias fn sp old buf ptr n s t count)
    (path : CheckedTrace p t u) :
    ViaTemporary p live response bias fn sp old buf ptr n s u count := by
  obtain ⟨mid, back, alloc, copy, trace⟩ := h
  exact ⟨mid, back, alloc, copy, trace.trans path⟩

/-- The pre-publication read guarantee covers disjoint caller memory. -/
theorem Source.stable (env : Source p live m bias sp low fs canary stack old buf bytes count)
    (kept : Before live sp old m out count) (span : Span live a k)
    (scratch : DisjointRead (low + 16) 120 a k)
    (frame : DisjointRead (sp + 736#64) 24 a k) : readLE out a k = readLE m a k :=
  kept _ _ (env.protect span scratch) (linkGap env.caller.depth scratch) frame

/-- Only scratch and temporary writes are allowed, so every
protected executable image remains available. -/
theorem Source.mapped (env : Source p live m bias sp low fs canary stack old buf bytes count)
    (kept : Before live sp old m out count) {code : Array (BitVec 8)}
    (mapped : Mapped a code m) (ex : UserSpan p.executable a code.size)
    (span : Span live a code.size) : Mapped a code out := by
  have scratch := textAway env.caller.write ex
  have frame := (textAway env.frame.2.1 ex).storeField 736 24 (by decide)
  intro i hi
  have same := env.stable kept (span.field i 1 (by omega)) (scratch.field i 1 (by omega))
    (frame.field i 1 (by omega))
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at same
  apply Eq.trans _ (mapped i hi)
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- Both copy routes fill the exact temporary allocation from the
inherited bytes and stop with the end cursor ready to publish. -/
theorem fill (env : Source p live m bias sp low fs canary stack old buf bytes count)
    (top : r 4 = sp) (bp : r 5 = sp + 1840)
    (runtime : Allocator p live response bias sp old bytes.length
      ⟨site bias, r, f, m, fs⟩ count)
    (library : Library p live response bias fn sp low old bytes.length m count) :
    ∃ ptr t,
      ViaTemporary p live response bias fn sp old buf ptr bytes.length
        ⟨site bias, r, f, m, fs⟩ t count ∧
      DataAllocation (beforeMove live old count) p ptr bytes.length ∧
      Ready (site bias) sp fs (r 12) ptr (lastSlot old count) bytes.length t ∧
      Before live sp old m t.mem count ∧
      Output.Header t.mem (sp + 736#64) ptr ptr (ptr + word bytes.length) ∧
      ∀ i, (hi : i < bytes.length) → t.mem (ptr + word i) = bytes[i].toBitVec := by
  obtain ⟨ptr, rs, out, reach, alloc, rsp, fp, obj, dst, src, size, keep, head⟩ :=
    temporary env top bp runtime
  obtain ⟨t, via, ready, stable, copy⟩ :=
    move env reach rfl keep rsp fp dst src size alloc library
  rw [obj] at ready
  refine ⟨ptr, t, ⟨_, _, reach, via, .refl⟩, alloc, ready, ?_, head.after ?_, ?_⟩
  · exact fun x k span safe gap =>
      (stable x k span safe).trans (keep x k span safe gap)
  · intro i hi
    have scratch := (above env.caller.depth).storeField 16 120 (by decide)
    have span := env.protect env.frame.2.2.1 scratch
    exact stable _ _ ((span.field 736 24 (by decide)).field i 8 hi)
      (((spareLink sp).field 736 24 (by decide)).field i 8 hi)
  intro i hi
  have same := env.stable keep (env.payload.2.1.field i 1 (by omega))
    (env.payload.2.2.1.field i 1 (by omega)) (env.temporary.2.2.field i 1 (by omega))
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at same
  refine (copy i hi).trans (Eq.trans ?_ (env.item.2 i hi))
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

end BtcLean.Impl.ISA.X86.Eval.Dup
