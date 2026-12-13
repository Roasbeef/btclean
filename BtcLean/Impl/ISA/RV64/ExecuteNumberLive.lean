import BtcLean.Impl.ISA.RV64.ExecuteNumberStack

/-!
  # Preserving the first RV64 stack item across makeslice

  The allocator may use the outgoing argument slots. It preserves
  the live caller ranges, the saved number, the engine and the
  first item slot. The old slot contents need no initial value.

  Checked claims:
  * The saved PushInt arguments survive the allocator call.
  * The engine stack still has depth zero and capacity 1003.
  * Live inputs outside the original stack frame remain unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps word)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g : Word} {s t start : State}
  {respond : State → Option State} {buf : Word} {n : Nat} {op : UInt8}

/-- The caller names the byte ranges live across the allocation.
The runtime may use its outgoing argument area within PushInt. -/
structure NumberLive (live protect : Word → Prop) (old vm main : Word) : Prop where
  /-- Original caller inputs and linked symbols remain live. -/
  original : ∀ x, live x → protect x
  /-- The link, receiver, value and magnitude must survive. -/
  slots : NumberSlots protect (numberBase old)
  /-- The suspended frames extend to the original caller stack pointer. -/
  stack : Span protect (dispatchBase old) 472
  /-- The engine remains live. -/
  engine : Span protect vm 440
  /-- The new buffer must miss the item slot. -/
  item : Span protect main 24

/-- The allocator's response preserves the live inputs outside the
original constructor frame. -/
theorem NumberLive.kept (regions : NumberLive live protect old vm main)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (free : StackClear live old) (frame : NumberStack p live old vm main)
    (keep : Keeps protect (numberHeap s.mem old vm ra op n) heap) :
    Preserved live old 296 m heap := by
  intro a k span sep
  exact (keep.read (span.mono regions.original)).trans
    (numberHeap_kept h free frame ra op n a k span sep)

/-- The saved receiver, original number and magnitude agree with the
linked request, and the saved return link points to the dispatcher. -/
theorem NumberLive.saved (regions : NumberLive live protect old vm main)
    (keep : Keeps protect (numberHeap m old vm ra op n) heap) :
    let sp := numberBase old
    readLE heap sp 8 = btcdRV64DispatchOpcodeBase + 482 ∧
      readLE heap (sp + 104) 8 = BitVec.ofNat 64 n ∧
      readLE heap (sp + 128) 8 = vm + 288 ∧ readLE heap (sp + 136) 8 = BitVec.ofNat 64 n :=
  regions.slots.saved keep

/-- Dispatch, PushInt and the allocator leave each engine field
as it was at the initial dispatch call. -/
theorem NumberLive.field (regions : NumberLive live protect old vm main)
    (frame : NumberStack p live old vm main)
    (keep : Keeps protect (numberHeap m old vm ra op n) heap) {off : Word} {k : Nat}
    (fits : off.toNat + k ≤ 440) :
    readLE heap (vm + off) k = readLE (dispatchMemory m old vm ra op) (vm + off) k := by
  have alive := regions.engine.field off.toNat k fits
  have first := frame.engine.field off.toNat k fits
  have second := frame.caller.engine.field off.toNat k fits
  simp only [BitVec.ofNat_toNat] at alive first second
  exact (keep.read alive).trans ((numberFrame_framed _ _ _ _ _ _ _ first).trans
    (dispatchStores_framed _ _ _ _ _ _ second))

/-- The main stack still has the original pointer and capacity and
no items when makeslice returns. -/
theorem NumberLive.empty (regions : NumberLive live protect old vm main)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (frame : NumberStack p live old vm main)
    (keep : Keeps protect (numberHeap s.mem old vm ra op n) heap) :
    SliceAt heap (vm + 288) main 0 1003 := by
  simp (disch := decide) only [SliceAt, BitVec.add_assoc, regions.field frame keep]
  simpa only [SliceAt, BitVec.add_assoc] using dispatchEmpty h clear ra op

end BtcLean.Impl.ISA.RV64.Execute
