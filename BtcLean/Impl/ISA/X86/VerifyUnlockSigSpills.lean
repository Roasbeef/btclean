import BtcLean.Impl.ISA.X86.VerifyUnlockSigSize
import BtcLean.Impl.ISA.X86.EvalSignatureFill

/-!
  # The script builder's seven saved words and link

  The canary is just above the marker bytes. Both width-dependent
  stores and all nested calls finish below it. The outer return
  address is just above the six register spills.

  Checked claims:
  * The measured signature route leaves the real saved values and link.
  * The full canonical header path preserves all eight words.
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

/-- The active builder frame contains a matching canary, the six
entry register values and the +539 return to EvalChecksig. -/
def BuilderSaved (m : Memory) (r : Nat → Word) : Prop :=
  readLE m (builderSP + 8) 8 = readLE m (0x6000 + 40) 8 ∧
  readLE m (builderSP + 24) 8 = r 3 ∧ readLE m (builderSP + 32) 8 = r 5 ∧
  readLE m (builderSP + 40) 8 = r 12 ∧ readLE m (builderSP + 48) 8 = r 13 ∧
  readLE m (builderSP + 56) 8 = r 14 ∧ readLE m (builderSP + 64) 8 = r 15 ∧
  readLE m (builderSP + 72) 8 = coreAMD64EvalCheckSigBase + 539

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- All eight words survive the three marker branches at +90. -/
theorem SignatureHeader.saved
    (h : SignatureHeader hash signature key array ptr address v u entry s t z out y) :
    BuilderSaved y.mem t.regs := by
  let saved := storeLE 8 (Eval.Signature.prologue t.mem builderSP t.regs)
    (builderSP + 8) (readLE t.mem (0x6000 + 40) 8)
  have before : HeaderReads saved z.mem := by
    intro a k stack _
    have gap : DisjointRead (builderSP + markerOffset signature.length) 1 a k := by
      unfold markerOffset
      split_ifs
      · exact stack.storeField 75 1 (by decide)
      · exact stack.storeField 76 1 (by decide)
      · exact stack.storeField 78 1 (by decide)
    have link : DisjointRead (builderSP - 8) 8 a k := stack.storeField 64 8 (by decide)
    rw [h.marker.start.called.stores, marked, link.read_store, gap.read_store,
      h.marker.start.start.path.tls]
  have keep : HeaderReads saved y.mem := by
    intro a k stack obj
    rw [h.ready.frame _ _ stack obj, h.marker.returned.frame _ _ (stack.storeField 0 64
      (by decide)) obj, before _ _ stack obj]
  have ret := h.marker.start.start.links.1
  rw [h.marker.start.start.top] at ret
  change readLE t.mem (builderSP + 72) 8 = _ at ret
  unfold HeaderReads at keep
  simp (disch := first | apply separate <;> decide | fail) only
    [BuilderSaved, keep, saved, Eval.Signature.prologue, DisjointRead.read_store,
      Scan.read_eight, true_and, ret]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
