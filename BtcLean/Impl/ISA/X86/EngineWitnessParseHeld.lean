import BtcLean.Impl.ISA.X86.EngineWitnessParseAnswer
import BtcLean.Impl.ISA.X86.ExecuteParseBranch

/-!
  # Preservation of the selected x86-64 parser frame

  Checked claims:
  * The two primitive calls can each overwrite private scratch and
    spill the pointer. Both leave the caller’s saved method, argument
    and return words intact.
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

variable {method : UInt8} {scratch : Memory} {accepted : Bool}

/-- The parser's reserved bytes, including possible private scratch
below the current link, end at the seventh argument slot. -/
def parseExtent : Nat := shaScratch valueFrame + 200

/-- The original parser frame and caller-visible memory after a primitive. -/
structure ParseHeld (out t : State) (method : UInt8) : Prop where
  /-- The frame pointer and Go thread remain available. -/
  regs : t.regs 5 = valueFrame + 128 ∧ t.regs 14 = 0x6000
  /-- The TLS base and XMM15 survive. -/
  abi : t.fsBase = out.fsBase ∧ t.regs 46 = out.regs 46 ∧ t.regs 47 = out.regs 47
  /-- All active parser slots retain their exact words. -/
  saved : EncodingSaved out t.mem method
  /-- All bytes outside the reserved area remain unchanged. -/
  frame : Framed out.mem t.mem 0x7000 parseExtent

/-- The public-key call supplies the initial caller invariant. -/
theorem EncodingState.parse (st : EncodingState out t method) : ParseHeld out t method := by
  refine ⟨⟨st.bp, st.g⟩, st.abi, st.saved, fun a n gap => ?_⟩
  exact st.frame _ _ (gap.storeField (shaScratch valueFrame) 200 (by decide))

/-- Either modeled leaf preserves the original caller across its own scratch. -/
theorem ParseHeld.answer (held : ParseHeld out t method)
    (reply : ParseAnswer scratch t u accepted) : ParseHeld out u method := by
  obtain ⟨bp, g, tls, lo, hi⟩ := reply.abi
  refine ⟨⟨bp.trans held.regs.1, g.trans held.regs.2⟩, ⟨tls.trans held.abi.1,
    lo.trans held.abi.2.1, hi.trans held.abi.2.2⟩, ?_, ?_⟩
  · have frame := reply.frame
    unfold Framed at frame
    simp (disch := exact separate (by decide) (by decide) (by decide))
      only [EncodingSaved, frame]
    exact held.saved
  intro a n gap
  have lo : parseScratch + 16 ≤ parseExtent := by decide
  exact (reply.frame _ _ (fun i hi => lo.trans (gap i hi))).trans (held.frame _ _ gap)

/-- Between primitive calls only a fresh return address can be stored. -/
theorem ParseHeld.after (held : ParseHeld out t method)
    (bp : u.regs 5 = t.regs 5) (g : u.regs 14 = t.regs 14)
    (tls : u.fsBase = t.fsBase) (lo : u.regs 46 = t.regs 46) (hi : u.regs 47 = t.regs 47)
    (frame : Framed t.mem u.mem valueFrame 56) : ParseHeld out u method := by
  refine ⟨⟨bp.trans held.regs.1, g.trans held.regs.2⟩, ⟨tls.trans held.abi.1,
    lo.trans held.abi.2.1, hi.trans held.abi.2.2⟩, ?_, ?_⟩
  · unfold Framed at frame
    simp (disch := exact separate (by decide) (by decide) (by decide))
      only [EncodingSaved, frame]
    exact held.saved
  exact fun _ _ gap => (frame _ _ (gap.storeField (shaScratch valueFrame) 56 (by decide))).trans
    (held.frame _ _ gap)

/-- Live code and caller data outside private stack storage are retained. -/
theorem ParseHeld.kept (held : ParseHeld out t method) :
    Core.Heap.Preserved live old 296 out.mem t.mem :=
  fun _ _ span gap => held.frame _ _ (outside (by decide) (by decide) span gap)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
