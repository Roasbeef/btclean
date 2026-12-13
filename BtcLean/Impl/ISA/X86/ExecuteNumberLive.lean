import BtcLean.Impl.ISA.X86.ExecuteNumberCall
import BtcLean.Impl.ISA.X86.ExecuteZeroFrame

/-!
  # Preserving the x86-64 dispatcher across makeslice

  The allocator may use the outgoing argument slots. It preserves
  the caller's suspended frames and the receiver and integer saved
  by PushInt.

  Checked claims:
  * The dispatcher link and three saved words survive makeslice.
  * The main stack still has depth zero and capacity 1003.
  * The original live inputs outside the constructor are unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp fs vm pair script cap main alt bp ra g buf : Word} {s t start : State}
  {respond : State → Option State} {f : Flags} {op : UInt8} {n : Nat}

/-- The caller names the byte ranges live across the allocation.
The runtime may use its outgoing argument area within PushInt. -/
structure NumberLive (live protect : Word → Prop) (old vm main : Word) : Prop where
  /-- Original caller inputs and linked symbols remain live. -/
  original : ∀ x, live x → protect x
  /-- The base pointer, link, receiver and value must survive. -/
  slots : Span protect (numberBase old + 112) 32
  /-- The suspended frames extend to the original caller stack pointer. -/
  stack : Span protect (child old) 440
  /-- The engine remains live. -/
  engine : Span protect vm 440
  /-- The new buffer must miss the item slot. -/
  item : Span protect main 24

/-- The allocator's response preserves the live inputs outside the
original constructor frame. -/
theorem NumberLive.kept (regions : NumberLive live protect old vm main)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (free : StackClear live old) (frame : NumberStack p live old vm main)
    (keep : Keeps protect (numberHeap s.mem old vm (r 5) ra op n) heap) :
    Preserved live old 296 m heap := by
  intro a k span sep
  exact (keep.read (span.mono regions.original)).trans
    (numberHeap_kept h free frame ra op n a k span sep)

/-- The dispatcher's base pointer, link, receiver and originally
decoded number survive the byte allocation. -/
theorem NumberLive.saved (regions : NumberLive live protect old vm main)
    (keep : Keeps protect (numberHeap m old vm bp ra op n) heap) :
    let sp := numberBase old
    readLE heap (sp + 112) 8 = child old + 32 ∧
      readLE heap (sp + 120) 8 = btcdAMD64DispatchOpcodeBase + 485 ∧
      readLE heap (sp + 128) 8 = vm + 288 ∧ readLE heap (sp + 136) 8 = BitVec.ofNat 64 n := by
  have saved := regions.slots.field 0 8 (by decide)
  have a := regions.slots.field 8 8 (by decide)
  have b := regions.slots.field 16 8 (by decide)
  have c := regions.slots.field 24 8 (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
    at saved a b c
  have words := (numberFrame_saved (handlerMemory m (child old) vm bp ra op)
    (numberBase old) (child old + 32) (vm + 288) (BitVec.ofNat 64 n)).2
  exact ⟨(keep.read saved).trans words.1, (keep.read a).trans words.2.1,
    (keep.read b).trans words.2.2.1, (keep.read c).trans words.2.2.2⟩

/-- The request and allocation preserve every engine field. -/
theorem NumberLive.field (regions : NumberLive live protect old vm main)
    (frame : NumberStack p live old vm main)
    (keep : Keeps protect (numberHeap m old vm bp ra op n) heap) {off : Word} {k : Nat}
    (fits : off.toNat + k ≤ 440) :
    readLE heap (vm + off) k =
      readLE (handlerMemory m (child old) vm bp ra op) (vm + off) k := by
  have alive := regions.engine.field off.toNat k fits
  have apart := frame.engine.field off.toNat k fits
  simp only [BitVec.ofNat_toNat] at alive apart
  exact (keep.read alive).trans (numberFrame_framed _ _ _ _ _ _ _ apart)

/-- The main stack still has the original pointer and capacity and
no items when makeslice returns. -/
theorem NumberLive.empty (regions : NumberLive live protect old vm main)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (frame : NumberStack p live old vm main)
    (keep : Keeps protect (numberHeap s.mem old vm (r 5) ra op n) heap) :
    SliceAt heap (vm + 288) main 0 1003 := by
  simp (disch := decide) only [SliceAt, BitVec.add_assoc, regions.field frame keep]
  simpa only [SliceAt, BitVec.add_assoc] using handlerEmpty h clear ra op

end BtcLean.Impl.ISA.X86.Execute
