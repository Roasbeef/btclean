import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerReject
import BtcLean.Impl.ISA.X86.EvalCheckerExit

/-!
  # Recover the interpreter frame after the checker returns

  The caller still needs the saved words from before it constructed
  the signature push. Early rejection uses the scanner scratch. The
  verifier can use the stack down to 0x27000. Ordinary hashing reaches
  0x26058 and keeps the same upper bound below the helper's saved words.

  Checked claims:
  * The same earlier builder and helper entry determine the saved registers.
  * All interpreter locals outside the end spill and Boolean slot survive.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Checker
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat}

variable {i : Nat}

variable {start signed sigEntry keyEntry result : State} {target : Word}

/-- The helper can change its own scratch region, the short-lived
signature storage, the occupied-end spill and the Boolean slot. -/
def CheckerReads (m heap : Memory) : Prop :=
  ∀ a k, DisjointRead (scratchAt (sp - 8)) 4104 a k →
    DisjointRead signatureBuffer 784 a k →
    DisjointRead (sp + 56) 8 a k → DisjointRead (sp + 178) 1 a k →
    readLE heap a k = readLE m a k

/-- The early return preserves all other reads. The return through
the verifier preserves all other reads in the live area. -/
def CheckerReadsAfter (copy : CheckerCopy) (m heap : Memory) (deep : Bool := false) : Prop :=
  match copy with
  | none => CheckerReads m heap
  | some _ => ∀ a k, Span live a k → ScratchGap deep a k →
      DisjointRead signatureBuffer 784 a k →
      DisjointRead (sp + 56) 8 a k → DisjointRead (sp + 178) 1 a k →
      readLE heap a k = readLE m a k

variable {copy : CheckerCopy} {deep : Bool}

/-- Every live word outside the four allowed regions keeps its value. -/
theorem CheckerReadsAfter.read (h : CheckerReadsAfter copy m heap deep)
    (a : Word) (k : Nat) (area : Span live a k)
    (scratch : ScratchGap deep a k)
    (buf : DisjointRead signatureBuffer 784 a k) (endPtr : DisjointRead (sp + 56) 8 a k)
    (slot : DisjointRead (sp + 178) 1 a k) : readLE heap a k = readLE m a k := by
  cases copy with
  | none => exact h a k (ScratchGap.outer scratch) buf endPtr slot
  | some _ => exact h a k area scratch buf endPtr slot

/-- Storing a result byte in the designated slot preserves the
reads guaranteed by either path. -/
theorem CheckerReadsAfter.output (h : CheckerReadsAfter copy m heap deep) (ok : Bool := false) :
    CheckerReadsAfter copy m (storeLE 1 heap (sp + 178) (if ok then 1 else 0)) deep := by
  cases copy with
  | none =>
    intro a k scratch buf endPtr slot
    exact (slot.read_store ..).trans (h a k scratch buf endPtr slot)
  | some _ =>
    intro a k area scratch buf endPtr slot
    exact (slot.read_store ..).trans (h a k area scratch buf endPtr slot)

variable [supplied : Core.CallerMemory (BitVec 64)] {ok : Bool}

/-- After the builder, the stores to live memory stay below the
caller's saved guard and all six callee-save words. -/
theorem KeyReturned.progress
    (h : KeyReturned hash signature key ptr address array v u entry back copy ok deep) :
    ∃ buffer s t done last, BuiltPush hash signature key ptr address array buffer
      v u s t done last ∧ AfterBuilder copy last.mem back.mem deep := by
  obtain ⟨result, enc, call⟩ := h.start.path
  obtain ⟨_, last, _, _, checks⟩ := enc.1
  obtain ⟨_, _, _, prior⟩ := checks.prior
  obtain ⟨_, _, _, built⟩ := prior.returned.scan.start.1
  refine ⟨_, _, _, _, _, built, ?_⟩
  have old : Scan.Framed last.mem (checkerSaves entry) findScratch 368 := by
    intro a k away
    have low := away.storeField 0 288 (by decide)
    have spill := away.storeField 296 4 (by decide)
    exact (checkerGuardFrame entry _ _ (away.storeField 64 216 (by decide))).trans
      ((call.reads _ _ low spill).trans ((checks.reads _ _ low spill).trans
        (prior.returned.writes _ _ low (away.storeField 336 32 (by decide)))))
  cases copy with
  | none =>
    have same : back.mem = checkerSaves entry := h.mem
    exact same.symm ▸ old
  | some _ =>
    intro a k area gap
    have slots : CheckerGap deep 1176 a k := by
      cases deep with
      | false => exact gap.storeField 0 1176 (by decide)
      | true => exact gap.storeField 0 5184 (by decide)
    exact (h.mem a k area slots).trans
      (old _ _ ((CheckerGap.base gap).storeField 960 368 (by decide)))

/-- The actual interpreter entry and its call determine the saved
words and TLS guard, original caller link and surviving frame reads. -/
theorem KeyReturned.caller
    (h : KeyReturned hash signature key ptr address array v u entry back copy ok deep) :
    ∃ target s, BoundSigCall hash signature key array ptr address v u target s ∧
      HelperSaved back.mem s.regs ∧ Caller back.mem ∧
      readLE back.mem (helperSP + 120) 8 = readLE back.mem (0x6000 + 40) 8 ∧
      readLE back.mem (helperSP + 184) 8 = coreAMD64EvalScriptBase + 13704 ∧
      CheckerReadsAfter copy target.mem back.mem deep := by
  obtain ⟨_, _, _, _, last, built, frame⟩ := h.progress
  obtain ⟨target, _, _, _, _, _, _, header, _⟩ := built.path
  have start := header.marker.start.start
  refine ⟨_, _, start.start, ?_, built.pushed.caller.afterScope deep ?_, ?_, ?_, ?_⟩
  · simp (disch := first | exact held (by decide) |
      cases deep <;> exact separate (by decide) (by decide) (by decide)) only
      [HelperSaved, frame.read]
    exact built.pushed.saved
  · intro a n area gap _ _ _
    exact frame.read a n area (ScratchGap.builder gap)
  · rw [frame.read _ _ (held (by decide))
        (by cases deep <;> exact separate (by decide) (by decide) (by decide)),
      frame.read _ _ (held (by decide))
        (by cases deep <;> exact separate (by decide) (by decide) (by decide))]
    exact built.pushed.guard
  · rw [frame.read _ _ (held (by decide))
        (by cases deep <;> exact separate (by decide) (by decide) (by decide))]
    exact built.pushed.link
  have common (a : Word) (n : Nat) (gap : DisjointRead (scratchAt (sp - 8)) 4104 a n)
      (buf : DisjointRead signatureBuffer 784 a n) (endPtr : DisjointRead (sp + 56) 8 a n)
      (ok : DisjointRead (sp + 178) 1 a n) : readLE last.mem a n = readLE target.mem a n := by
    rw [built.pushed.returned.reads a n (gap.storeField 3728 152 (by decide))
        (gap.storeField 3960 32 (by decide)) buf,
      start.path.frame a n (gap.storeField 3872 192 (by decide)), start.start.mem]
    exact Eval.CheckSig.atCallRead _ _ (gap.storeField 4064 40 (by decide)) endPtr ok
  cases copy with
  | none =>
    intro a n gap buf endPtr ok
    exact (frame a n (gap.storeField 3592 368 (by decide))).trans (common a n gap buf endPtr ok)
  | some _ =>
    intro a n area gap buf endPtr ok
    exact (frame a n area (ScratchGap.builder gap)).trans
      (common a n (ScratchGap.outer gap) buf endPtr ok)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
