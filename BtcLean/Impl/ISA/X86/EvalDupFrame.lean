import BtcLean.Impl.ISA.X86.EvalDupDelete

/-!
  # Live fields across the x86-64 OP_DUP calls

  The temporary header occupies RSP + 736 through RSP + 759.
  Its writes leave the counters, reader, caller saves and
  alternate stack untouched.

  Checked claims:
  * The release preserves both heap vectors and the stack header.
  * The caller retains its exit frame through the helper and
    external runtime replies.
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

open Payload (withBuffer FullCalls)
open StackCopy (bothArrays afterMove)

/-- The returned slots and all of their bytes survive release
of the temporary with the scratch area left unprotected. -/
theorem Pair.after (h : Pair stack array buf fresh bytes heap)
    (space : Room p live array fresh bytes.length)
    (span : Span live stack 24) (obj : DisjointRead (low + 16) 120 stack 24)
    (source : Span live buf bytes.length) (gap : DisjointRead (low + 16) 120 buf bytes.length)
    (frame : Span live (low + 16) 120)
    (kept : Heap.Preserved (afterMove live array fresh 1 bytes.length) (low + 16) 120 heap out) :
    Pair stack array buf fresh bytes out := by
  have slots := space.stored.1
  have data := space.stored.2
  have outside := (space.1.apart frame).flip
  have free := (space.2.apart (frame.mono (fun _ h => .inl h))).flip
  refine ⟨h.1.after ?_, ⟨h.2.1.1.after ?_, ?_⟩, h.2.2.1.after ?_, ?_⟩
  · intro i hi
    exact kept _ _ (StackCopy.afterMove_prior (span.field i 8 hi)) (obj.field i 8 hi)
  · intro i hi
    exact kept _ _ (slots.field i 8 (by omega)) (outside.field i 8 (by omega))
  · exact fun i hi => (kept.byte (StackCopy.afterMove_prior source) gap hi).trans (h.2.1.2 i hi)
  · intro i hi
    exact kept _ _ ((slots.field 24 24 (by decide)).field i 8 hi)
      ((outside.field 24 24 (by decide)).field i 8 hi)
  · exact fun i hi => (kept.byte data free hi).trans (h.2.2.2 i hi)

/-- Release at the same helper scratch slots keeps the caller's prior
observations valid. -/
theorem Effects.after (h : Effects live low sp stack m heap)
    (kept : Heap.Preserved (afterMove live array fresh count n) (low + 16) 120 heap out) :
    Effects live low sp stack m out :=
  fun _ _ region scratch frame obj =>
    (kept _ _ (StackCopy.afterMove_prior region) scratch).trans (h _ _ region scratch frame obj)

/-- Every unchanged interpreter field, including the incoming
return word, keeps its original value. -/
theorem Source.slot (env : Source p live m bias sp low fs canary stack old buf bytes count)
    (kept : Effects live low sp stack m out)
    (off : Word) (j : Nat) (bound : off.toNat + j ≤ 1856)
    (free : off.toNat + j ≤ 736 ∨ 760 ≤ off.toNat) :
    readLE out (sp + off) j = readLE m (sp + off) j := by
  apply kept
  · simpa using env.frame.2.2.1.field off.toNat j bound
  · simpa using ((above env.caller.depth).storeField 16 120 (by decide)).field off.toNat j bound
  · apply DisjointRead.atOffsets
    intro i
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · simpa using env.frame.2.2.2.1.field off.toNat j bound

/-- All interpreter return resources survive the actual allocation,
copy, growth and release calls. -/
theorem Source.exit (env : Source p live m bias sp low fs canary stack old buf bytes count)
    (kept : Effects live low sp stack m out)
    (frame : ExitFrame p m (bias + coreAMD64EvalScriptBase) sp fs ret err r) :
    ExitFrame p out (bias + coreAMD64EvalScriptBase) sp fs ret err r := by
  have same := env.slot kept
  have key := kept _ _ env.caller.key.1
    (env.caller.key.2.2.2.1.storeField 16 120 (by decide))
    (frame.safe.storeField 736 24 (by decide)) env.caller.key.2.2.2.2
  refine ⟨env.imageAfter kept frame.image frame.exec env.text, frame.exec, frame.access,
    frame.write, frame.stack, frame.kept.after ?_ key (same _ _ (by decide) (by decide)),
    frame.safe, frame.out, frame.apart, (same _ _ (by decide) (by decide)).trans frame.slot,
    (same _ _ (by decide) (by decide)).trans frame.one,
    (same _ _ (by decide) (by decide)).trans frame.empty,
    (same _ _ (by decide) (by decide)).trans frame.alt,
    (same _ _ (by decide) (by decide)).trans frame.last⟩
  intro off lo hi
  exact same _ _ (by omega) (by omega)

end BtcLean.Impl.ISA.X86.Eval.Dup
