import BtcLean.Impl.ISA.X86.EngineWitnessSigningStored
import BtcLean.Impl.ISA.X86.EngineWitnessSigningSerializer
import BtcLean.Impl.ISA.X86.ExecuteSigningDriver

/-!
  # Invocation of the linked hash driver

  Checked claims:
  * The allocator's checked continuation writes the callback
    captures and passes the closure to DoubleHashRaw. The actual
    pushed link is +668 in the signing caller.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {w : State}

/-- The three checked capture stores, saved method and driver link
in the order observed by the signing caller. -/
def signingCallMemory (m : Memory) : Memory :=
  storeLE 8 (signingTag (signingClosure m signingSP singlePtr) signingSP) signingSP
    (btcdAMD64CalcSignatureHashBase + 668)

/-- The complete call from the ordinary allocation response. -/
structure SigningInvocation (g x : State) : Prop where
  /-- Execution from the reached caller to the linked entry. -/
  trace : CheckedTrace permissions g x
  /-- The callee is the linked hash driver. -/
  pc : x.pc = btcdAMD64DoubleHashRawBase
  /-- The driver receives the original stack and thread. -/
  caller : x.regs 4 = signingSP ∧ x.regs 5 = signingSP + 240 ∧ x.regs 14 = 0x6000 ∧
    x.fsBase = g.fsBase ∧ x.regs 46 = 0 ∧ x.regs 47 = 0
  /-- The actual argument names the first word of the closure. -/
  arg : x.regs 0 = signingSP + 208
  /-- These four stores and the pushed link are the only changes. -/
  mem : x.mem = signingCallMemory g.mem

/-- The checked continuation uses the caller and result registers
of the actual grant, then pushes the measured link and jumps. -/
theorem SigningGrant.invoke (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b)
    (copied : CloneCopied body i method ptr code a b z)
    (ready : SigningReady body i method ptr code.length z w)
    (req : SigningRequest w k) (grant : SigningGrant scratch k g) :
    ∃ x, SigningInvocation g x := by
  have hold := (start.kept copied.kept).trans (ready.frame.kept.trans (grant.held req).kept)
  have img := entry.signing.after hold
  obtain ⟨_, top, bp, thread, _, low, high, _⟩ := grant.caller
  obtain ⟨sp, saved, gor, _, lo, hi⟩ := req.caller
  rw [sp] at top
  obtain ⟨_, c, path, atTag, sp1, bp1, g1, fs1, l1, h1, capture⟩ :=
    signingCapture (f := g.flags) (fs := g.fsBase) img.1 img.2.1
      (writable (by decide) (by decide)) top
  rw [← grant.pc] at path
  obtain ⟨_, x, step, pc, sp2, bp2, g2, fs2, l2, h2, arg, mem⟩ :=
    signingDriver (f := c.flags) (fs := c.fsBase)
      (Eval.preserve path img.1 img.2.1) img.2.1
      (readable (by decide)) (writable (by decide) (by decide)) (sp1.trans top)
  rw [← atTag] at step
  rw [capture, grant.result] at mem
  exact ⟨x, path.trans step, pc, ⟨sp2, bp2.trans (bp1.trans (bp.trans saved)),
    g2.trans (g1.trans (thread.trans gor)), fs2.trans fs1, l2.trans (l1.trans (low.trans lo)),
    h2.trans (h1.trans (high.trans hi))⟩, arg, mem⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
