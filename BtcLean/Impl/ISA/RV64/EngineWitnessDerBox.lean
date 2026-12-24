import BtcLean.Impl.ISA.RV64.EngineWitnessDerErrorEntry
import BtcLean.Impl.ISA.RV64.ExecuteDerBox
import BtcLean.Impl.ISA.RV64.ExecuteDropRuntime

/-!
  # The RV64 malformed DER conversion request

  The conversion sees the three-word local object and the actual
  type pointer. Its return address belongs to the fault selected by
  the signature checker.

  Checked claims:
  * The reached signature frame suffices for either public key length.
  * Every measured failure site reaches the same pinned runtime entry.
  * The code, pointer and length are readable at the passed address.
  * The conversion arguments leave the caller's live bytes intact.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8}
  {m : Memory} {a s t u v z : State} {flags : Script.Flags}

open TokenizerImages
open Scan (Framed)
open Btcd.RiscV (storeLE)

variable {fault : DerFailure} {c : State}

/-- The conversion's stack pointer after the linked call. -/
def derSlot : Word := policySP

/-- The actual conversion call receives the type and the three-word
error object created by the selected fault's checked stores. -/
structure DerBoxCall (fault : DerFailure) (z c : State) : Prop where
  /-- The linked stores and call begin at the branch's selected constructor. -/
  trace : CheckedTrace permissions z c
  /-- This is the conversion helper's linked entry point. -/
  pc : c.pc = btcdRV64ConvTBase
  /-- The return link identifies the selected epilogue. -/
  link : c.regs 1 = btcdRV64CheckSignatureEncodingBase + derLink fault
  /-- The conversion uses this checker's local frame. -/
  stack : c.regs 2 = derSlot
  /-- The goroutine is unchanged. -/
  thread : c.regs 27 = z.regs 27
  /-- The descriptor is the one loaded from the error table. -/
  descriptor : c.regs 10 = errorType btcdRV64ErrorITab
  /-- The second argument points to the first local word. -/
  source : c.regs 11 = derSlot + 24
  /-- The three stores are the only writes on this path. -/
  stores : c.mem = DerFailure.localError z.mem derSlot fault.message.1 fault

/-- The two prologue spills preserve the live caller regions. -/
theorem DerErrorEntry.kept (run : DerErrorEntry u z fault) :
    Core.Heap.Preserved live old 296 u.mem z.mem := by
  rw [run.spills]
  exact PolicyFrame.kept policyFrame_spills

/-- The signature checker sends the selected script error and
return link to the runtime conversion helper. -/
theorem DerErrorEntry.requestWithFrame (run : DerErrorEntry u z fault)
    (entry : SignatureEncodingFrame m flags i signature t u method)
    (drop : DropImages permissions live old m) :
    ∃ c, DerBoxCall fault z c := by
  have image := (entry.code (base := btcdRV64CheckSignatureEncodingBase)
    (bytes := btcdRV64CheckSignatureEncoding) 3 rfl).after run.kept
  have jump := drop.jump.after (entry.kept.trans run.kept)
  obtain ⟨c, trace, pc, link, sp, g, desc, obj, mem⟩ :=
    derBox (r := z.regs) (sp := derSlot) fault image.1 image.2.1
      (outside (by decide) (by decide) image.2.2.1 image.2.2.2) jump.1 jump.2.1
      (outside (by decide) (by decide) jump.2.2.1 jump.2.2.2)
      (writable (by decide) (by decide)) (by decide) run.stack
  rw [← run.pc] at trace
  exact ⟨c, trace, pc, link, sp, g, desc, obj, mem⟩

/-- The measured constructor reaches conversion with the checked
local object, the correct descriptor and the selected return link. -/
theorem DerErrorEntry.request (run : DerErrorEntry u z fault)
    (entry : EncodingRequest m flags i signature key t u method)
    (drop : DropImages permissions live old m) :
    ∃ c, DerBoxCall fault z c :=
  run.requestWithFrame entry.signatureFrame drop

/-- The checker writes only its local 48-byte conversion frame. -/
theorem DerBoxCall.frame (box : DerBoxCall fault z c) :
    Framed z.mem c.mem derSlot 48 := by
  rw [box.stores]
  exact DerFailure.localError_frame _ _ _ _

/-- The checked conversion call retains all live caller memory. -/
theorem DerBoxCall.kept (box : DerBoxCall fault z c) :
    Core.Heap.Preserved live old 296 z.mem c.mem :=
  fun _ _ span gap => box.frame _ _ (outside (by decide) (by decide) span gap)

/-- All three local fields are readable at the actual source address. -/
theorem DerBoxCall.fields (box : DerBoxCall fault z c) :
    Span permissions.readable (c.regs 11) 24 ∧
    ErrorAt c.mem (c.regs 11) (word fault.code) fault.message.1 fault.message.2.2 := by
  rw [box.source, box.stores]
  refine ⟨readable (by decide), ?_⟩
  exact DerFailure.localError_fields _ _ _ _

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
