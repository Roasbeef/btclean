import BtcLean.Impl.ISA.X86.EngineWitnessVerifierEncoding
import BtcLean.Impl.ISA.X86.ExecuteEncodingNext

/-!
  # The x86-64 parser across both encoding checks

  Checked claims:
  * The saved hash type, input words and parser link are above the
    encoding methods’ two stores and the new call link.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8}

/-- Each check and the calls between them preserve the parser's live slots,
the frame pointers, and every byte outside the byte parser's frame. -/
structure EncodingState (out t : State) (method : UInt8) : Prop where
  /-- The frame pointer remains in the parser's frame. -/
  bp : t.regs 5 = valueFrame + 128
  /-- The thread pointer is the original one. -/
  g : t.regs 14 = 0x6000
  /-- The TLS base and XMM15 are unchanged. -/
  abi : t.fsBase = out.fsBase ∧ t.regs 46 = out.regs 46 ∧ t.regs 47 = out.regs 47
  /-- The caller's live slots hold the two arguments and the hash type. -/
  saved : EncodingSaved out t.mem method
  /-- All stores are confined to the byte parser's frame and argument words. -/
  frame : Framed out.mem t.mem valueFrame 200

/-- The checked encoding request starts with the parser's saved slots. -/
theorem EncodingEntry.state (entry : EncodingEntry m body i sig h signature key s v out t method) :
    EncodingState out t method := by
  obtain ⟨_, _, _, bp, g, tls, lo, hi, _⟩ := entry.call
  exact ⟨bp, g.trans entry.parser.regs.2.2, ⟨tls, lo, hi⟩, entry.saved, entry.call.frame⟩

/-- The first seventy-two bytes cover all subsequent writes by both
encoding methods and each new call link. -/
theorem EncodingState.after (held : EncodingState out t method)
    (bp : u.regs 5 = t.regs 5) (g : u.regs 14 = t.regs 14)
    (tls : u.fsBase = t.fsBase) (lo : u.regs 46 = t.regs 46) (hi : u.regs 47 = t.regs 47)
    (frame : Framed t.mem u.mem valueFrame 72) : EncodingState out u method := by
  refine ⟨bp.trans held.bp, g.trans held.g, ⟨tls.trans held.abi.1, lo.trans held.abi.2.1,
    hi.trans held.abi.2.2⟩, ?_, ?_⟩
  · unfold Framed at frame
    simp (disch := exact separate (by decide) (by decide) (by decide))
      only [EncodingSaved, frame]
    exact held.saved
  intro a n gap
  have apart : DisjointRead valueFrame 72 a n := by
    simpa using gap.storeField 0 72 (by decide)
  exact (frame _ _ apart).trans (held.frame _ _ gap)

/-- Both methods retain the installed code and data outside private frames. -/
theorem EncodingState.kept (held : EncodingState out t method) :
    Core.Heap.Preserved live old 296 out.mem t.mem :=
  fun _ _ span gap => held.frame _ _ (outside (by decide) (by decide) span gap)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
