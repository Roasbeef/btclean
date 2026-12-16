import BtcLean.Impl.ISA.X86.VerifyUnlockSigInline

/-!
  # The signature helper's enclosing frame

  EvalChecksig and its signature builder have distinct frames.
  Across the whole builder path, the only permitted writes above
  its nested scratch are to the output object and its reserved data.

  Checked claims:
  * All other reads agree with the signature builder entry.
  * The six enclosing saves, guard, mode, link and result byte survive.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)

/-- The nested scratch, local output and reserved heap area exclude
the enclosing frame, interpreter link and original result byte. -/
def BuilderReads (before after : Memory) : Prop :=
  ∀ a k, DisjointRead (insertSP - 8) 152 a k → DisjointRead pushObject 32 a k →
    DisjointRead signatureBuffer 784 a k → readLE after a k = readLE before a k

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The prologue and every header route compose with the later
payload writes, preserving reads outside all three regions. -/
theorem SignatureHeader.reads
    (h : SignatureHeader hash signature key array ptr address v u entry s t z out y)
    (after : BodyReads y.mem m) : BuilderReads t.mem m := by
  intro a k stack script data
  have scratch : DisjointRead (insertSP - 8) 80 a k :=
    fun i hi => le_trans (by decide) (stack i hi)
  have moves : DisjointRead (insertSP - 8) 64 a k :=
    fun i hi => le_trans (by decide) (stack i hi)
  rw [after _ _ scratch script data, h.ready.frame _ _ scratch script,
    h.marker.returned.frame _ _ moves script]
  exact h.marker.start.called.kept (stack.storeField 72 72 (by decide))
    (stack.storeField 64 8 (by decide))

/-- EvalChecksig retains its original saves, guard, version, checker
pointer and interpreter link. The output byte remains initialized. -/
theorem AtSignatureBuilder.retained
    (start : AtSignatureBuilder hash signature key array ptr address v u entry s t)
    (keep : BuilderReads t.mem m) :
    HelperSaved m s.regs ∧ readLE m (helperSP + 120) 8 = readLE m (0x6000 + 40) 8 ∧
      (readLE m helperSP 8 = 0x4800 ∧ readLE m (helperSP + 44) 4 = 0) ∧
      readLE m (sp - 40) 8 = coreAMD64EvalScriptBase + 13704 ∧
      readLE m (sp + 178) 1 = 1 := by
  unfold BuilderReads at keep
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [HelperSaved, keep]
  exact ⟨start.saved, start.canary, start.mode, start.links.2, start.initial⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
