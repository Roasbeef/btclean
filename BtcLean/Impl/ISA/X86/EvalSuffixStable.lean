import BtcLean.Impl.ISA.X86.EvalSuffixRelease
import BtcLean.Impl.ISA.X86.EvalSuffixPrefix
import BtcLean.Impl.ISA.X86.EvalPayloadSequenceDelete

/-!
  # Storage surviving a failed reader's final sized delete

  The call pushes one link and may reuse the retired scratch space.
  The interpreter saves, thread canary, optional status slot and live
  main stack lie outside those areas.

  Checked claims:
  * Every stack allocation and the interpreter return frame survive.
  * The error write is idempotent after the reader release.
  * Clearing just that status in a comparison recovers the ordinary
    interpreter effect on the caller's live bytes.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open Truncated (writeError writeError_read)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {r : Nat → Word} {m heap out : Memory}
  {base sp low fs err canary ret data stop array buf a : Word} {items : Items}
  {k n cap count : Nat}

/-- After error reporting the reader release may reuse its buffer,
scratch and return link. It preserves all other protected bytes. -/
abbrev Reported (live : Word → Prop) (low sp array : Word) (count : Nat) (items : Items)
    (err : Word) (heap out : Memory) :=
  Heap.Preserved (protect live low array count items) (sp - 8) 8 (writeError heap err) out

/-- A live read outside the helper frame and status still observes
the value that preceded the failure handler. -/
theorem Reported.read (h : Reported live low sp array count items err heap out)
    (top : sp = low + 136) (span : Span live a n) (gap : DisjointRead low 136 a n)
    (safe : err ≠ 0 → DisjointRead err 4 a n) : readLE out a n = readLE heap a n :=
  (h _ _ (callerSpan _ _ _ span (gap.storeField 16 112 (by decide)))
    (linkAway top gap)).trans (writeError_read safe)

/-- The stack header array and all occupied payloads stay allocated
and retain their contents after the failed reader is released. -/
theorem Reported.stack (h : Reported live low sp array count items err heap out)
    (env : Inputs p live m r base sp low fs err canary data k)
    (stored : Stack p live heap array count items buf cap) :
    Appended p live out array count items := by
  have link : Span live (sp - 8) 8 := by
    rw [linkAt env.copy.depth]
    exact env.copy.frame.field 112 8 (by decide)
  have scratch : Span live (low + 16) 112 := by
    simpa using env.copy.frame.field 0 112 (by decide)
  refine (stored.after stored.reader ?_).stored
  intro a j span gap
  exact (h _ _ (protectedSpan span (gap _ _ scratch)) (gap _ _ link)).trans
    (writeError_read fun nz => gap _ _ (env.reserved.status nz).1)

/-- The guard pair, six register saves and caller link still give
the original checked return frame. -/
theorem Reported.saved (h : Reported live low sp array count items err heap out)
    (env : Inputs p live m r base sp low fs err canary data k)
    {prior : Memory} (exit : ExitFrame p prior base sp fs ret err r)
    (saved : Retained p heap sp fs ret r) : Retained p out sp fs ret r := by
  refine saved.after ?_ ?_ ?_
  · intro off _ hi
    have eq := h.read env.copy.depth (env.reserved.frame.field off.toNat 8 (by omega))
      ((above env.copy.depth).field off.toNat 8 (by omega)) fun nz =>
        (exit.out nz).2.field off.toNat 8 hi
    simpa using eq
  · exact h.read env.copy.depth env.copy.key.1 env.copy.key.2.2.2.1 fun nz => (exit.apart nz).1
  exact h.read env.copy.depth (env.reserved.frame.field 1848 8 (by decide))
    ((above env.copy.depth).field 1848 8 (by decide)) fun nz => (exit.apart nz).2

/-- A supplied slot outside the retired frame still holds exactly
the written status. Repeating this store has no effect. -/
theorem Reported.again (h : Reported live low sp array count items err heap out)
    (env : Inputs p live m r base sp low fs err canary data k)
    (safe : err ≠ 0 → DisjointRead (low + 16) 120 err 4) : writeError out err = out := by
  by_cases empty : err = 0
  · simp [writeError, empty]
  have held := callerSpan array count items (env.reserved.status empty).1
    (Output.narrow (safe empty) (by decide))
  have gap : DisjointRead (sp - 8) 8 err 4 := by
    rw [linkAt env.copy.depth]
    exact (safe empty).storeField 112 8 (by decide)
  funext x
  simp only [writeError, empty, ↓reduceIte, storeLE]
  split
  · rename_i hit
    have eq := h.byte held gap hit
    rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm err,
      BitVec.sub_add_cancel] at eq
    rw [eq]
    simp only [writeError, empty, ↓reduceIte, storeLE, hit]
  rfl

private theorem masked (same : ∀ i, i < n →
    out (a + word i) = writeError heap err (a + word i)) :
    readLE (reportSuccess out err) a n = readLE (reportSuccess heap err) a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (fun i hi => same i (by omega))]
    have eq := same n (by omega)
    unfold word at eq
    by_cases empty : err = 0 <;>
      simp only [reportSuccess, empty, ↓reduceIte, storeLE, eq, writeError]
    split <;> rfl

/-- Outside the stack and frames, masking the optional status word
recovers the caller's normal interpreter output relation. -/
theorem Reported.effects (h : Reported live low sp array count items err heap out)
    (frame : Frame p live r m low sp fs err ret stop heap)
    (top : sp = low + 136) : Numeric.Effects live r low sp err m (reportSuccess out err) := by
  intro a j span gap parent away
  have held := callerSpan array count items span (gap.storeField 16 112 (by decide))
  rw [masked (fun i hi => h.byte held (linkAway top gap) hi)]
  apply Numeric.sameClear
  intro i hi
  have fits : i + 1 ≤ j := hi
  have eq := frame.prior _ _ ⟨span.field i 1 fits, gap.field i 1 fits, away.field i 1 fits⟩
    (parent.field i 1 fits)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Eval.Payload.Sequence
