import BtcLean.Impl.ISA.X86.EngineWitnessDerErrorEntry
import BtcLean.Impl.ISA.X86.ExecuteDerBox
import BtcLean.Impl.ISA.X86.ExecuteDropRuntime

/-!
  # The x86-64 malformed DER conversion request

  The conversion sees the three-word local object and the actual
  type pointer. Its return address belongs to the fault selected by
  the signature checker.

  Checked claims:
  * Every measured failure site reaches the same pinned runtime entry.
  * The code, pointer and length are readable at the passed address.
  * The conversion arguments leave the caller's live bytes intact.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (live old window separate outside)
open RV64.NewEngine (Loaded)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8}
  {m : Memory} {a s t u v z : State} {flags : Script.Flags}

open TokenizerImages
open Scan (Framed)
open Btcd.RiscV (storeLE)

variable {fault : DerFailure} {c : State}

/-- The conversion's stack pointer after the linked call. -/
def derSlot : Word := valueFrame - 8

/-- The actual conversion call receives the type and the three-word
error object created by the selected fault's checked stores. -/
structure DerBoxCall (fault : DerFailure) (z c : State) : Prop where
  /-- The linked stores and call begin at the branch's selected constructor. -/
  trace : CheckedTrace permissions z c
  /-- This is the conversion helper's linked entry point. -/
  pc : c.pc = btcdAMD64ConvTBase
  /-- CALL pushes the selected return link below the checker frame. -/
  stack : c.regs 4 = derSlot
  /-- The saved frame, goroutine, TLS and XMM15 registers are unchanged. -/
  thread : c.regs 5 = z.regs 5 ∧ c.regs 14 = z.regs 14 ∧ c.fsBase = z.fsBase ∧
    c.regs 46 = z.regs 46 ∧ c.regs 47 = z.regs 47
  /-- The descriptor is the one loaded from the error table. -/
  descriptor : c.regs 0 = errorType btcdAMD64ErrorITab
  /-- The second argument points to the first local word. -/
  source : c.regs 3 = derSlot + 24
  /-- The three fields and pushed link are the only writes. -/
  stores : c.mem = storeLE 8 (DerFailure.localError z.mem derSlot fault.message.2.1 fault)
    derSlot (btcdAMD64CheckSignatureEncodingBase + derLink fault)

/-- The two prologue spills preserve the live caller regions. -/
theorem DerErrorEntry.kept (run : DerErrorEntry u z fault) :
    Core.Heap.Preserved live old 296 u.mem z.mem := by
  have frame : Framed u.mem z.mem valueFrame 72 := by
    rw [run.spills, encodingWrites]
    iterate 2 apply Framed.write (by decide)
    exact fun _ _ _ => rfl
  exact fun _ _ span gap => frame _ _ (outside (by decide) (by decide) span gap)

/-- The checker image preserved in the encoding frame executes the linked
runtime call for this exact error. -/
theorem DerErrorEntry.requestWithFrame (run : DerErrorEntry u z fault)
    (entry : EncodingReturnFrame m t u method) :
    ∃ c, DerBoxCall fault z c := by
  have image := (entry.code (base := btcdAMD64CheckSignatureEncodingBase)
    (bytes := btcdAMD64CheckSignatureEncoding) 2 rfl).after run.kept
  obtain ⟨_, c, trace, pc, sp, bp, g, fs, lo, hi, desc, obj, mem⟩ :=
    derBox (r := z.regs) (f := z.flags) (fs := z.fsBase) (sp := derSlot)
      fault image.1 image.2.1 (writable (by decide) (by decide)) run.stack.1
  rw [← run.pc] at trace
  exact ⟨c, trace, pc, sp, ⟨bp, g, fs, lo, hi⟩, desc, obj, mem⟩

/-- The measured constructor reaches conversion with the checked
local object, the correct descriptor and the selected return link. -/
theorem DerErrorEntry.request (run : DerErrorEntry u z fault)
    (entry : EncodingRequest m flags i signature key t u method) :
    ∃ c, DerBoxCall fault z c := by
  exact run.requestWithFrame entry.returnFrame

/-- The checker writes only its local 48-byte conversion frame. -/
theorem DerBoxCall.frame (box : DerBoxCall fault z c) :
    Framed z.mem c.mem derSlot 48 := by
  rw [box.stores]
  have frame := Framed.write (off := 0) (width := 8)
    (v := btcdAMD64CheckSignatureEncodingBase + derLink fault) (by decide)
    (DerFailure.localError_frame z.mem derSlot fault.message.2.1 fault)
  rw [show derSlot + 0 = derSlot from BitVec.add_zero _] at frame
  exact frame

/-- The checked conversion call retains all live caller memory. -/
theorem DerBoxCall.kept (box : DerBoxCall fault z c) :
    Core.Heap.Preserved live old 296 z.mem c.mem :=
  fun _ _ span gap => box.frame _ _ (outside (by decide) (by decide) span gap)

/-- The pushed return link leads to this fault's own epilogue. -/
theorem DerBoxCall.link (box : DerBoxCall fault z c) :
    readLE c.mem (c.regs 4) 8 = btcdAMD64CheckSignatureEncodingBase + derLink fault := by
  rw [box.stack, box.stores, Scan.read_eight]

/-- All three local fields are readable at the actual source address. -/
theorem DerBoxCall.fields (box : DerBoxCall fault z c) :
    UserSpan permissions.readable (c.regs 3) 24 ∧
    ErrorAt c.mem (c.regs 3) (word fault.code) fault.message.2.1 fault.message.2.2 := by
  rw [box.source, box.stores]
  refine ⟨readable (by decide), ?_⟩
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [ErrorAt, DisjointRead.read_store]
  exact DerFailure.localError_fields _ _ _ _

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
