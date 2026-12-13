import BtcLean.Impl.ISA.X86.ExecuteNumberResult
import BtcLean.Impl.ISA.X86.ExecuteSaved

/-!
  # The suspended frames after the x86-64 number push

  PushInt writes a byte, a stack depth and an item header. These
  stores miss the live caller inputs and the preserved dispatcher,
  opcode, Step and wrapper slots.

  Checked claims:
  * The first stack item contains the encoded number.
  * The saved callers, both links and both frame pointers survive.
  * Original live reads outside the constructor frame are preserved.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.Execute (itemApart numbered_read)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap out : Memory} {r : Nat → Word}
  {old sp fs vm pair script cap main alt bp ra g buf : Word} {s t start : State}
  {respond : State → Option State} {f : Flags} {op : UInt8} {n : Nat}

/-- The depth, item header and encoded byte are readable after PushInt. -/
theorem Numbered.fields (result : Numbered p protect s.mem old vm main (r 5) ra buf op n out)
    (regions : NumberLive live protect old vm main)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (frame : NumberStack p live old vm main) (hi : n ≤ 16) :
    SliceAt out (vm + 288) main 1 1003 ∧ SliceAt out main buf 1 9 ∧
      readLE out buf 1 = BitVec.ofNat 64 n := by
  obtain ⟨storage, heap, keep, rfl⟩ := result
  exact numbered_fields storage regions.engine regions.item (itemEngine h)
    (regions.empty h clear frame keep) hi

/-- The new buffer, depth and item stores miss the original protected
ranges outside the constructor frame. -/
theorem Numbered.kept (result : Numbered p protect s.mem old vm main (r 5) ra buf op n out)
    (regions : NumberLive live protect old vm main)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (free : StackClear live old) (frame : NumberStack p live old vm main) :
    Preserved live old 296 m out := by
  obtain ⟨storage, heap, keep, rfl⟩ := result
  intro a k span sep
  have payload := storage.apart (span.mono regions.original)
  have depth := ((returnedFrame h).engine.apart span).storeField 296 8 (by decide)
  have ⟨_, _, _, _, _, _, _, _, _, _, _, items, _, _⟩ := h
  have item := itemApart items span
  exact (numbered_read payload depth item heap n).trans
    (regions.kept h free frame keep a k span sep)

/-- Every word in the caller region retains its value from the
dispatcher prologue. -/
theorem Numbered.caller (result : Numbered p protect m old vm main bp ra buf op n out)
    (regions : NumberLive live protect old vm main)
    (clear : Clear old vm 440) (item : DisjointRead main 24 (child old) 440)
    {off : Word} (fits : off.toNat + 8 ≤ 440) :
    readLE out (child old + off) 8 =
      readLE (handlerMemory m (child old) vm bp ra op) (child old + off) 8 := by
  obtain ⟨storage, heap, keep, rfl⟩ := result
  have span := regions.stack.field off.toNat 8 fits
  have depth := ((separate clear).flip.storeField 296 8 (by decide)).field off.toNat 8 fits
  have slot := item.field off.toNat 8 fits
  have stack := (number_apart old).field off.toNat 8 fits
  simp only [BitVec.ofNat_toNat] at span depth slot stack
  exact (numbered_read (storage.apart span) depth slot heap n).trans
    ((keep.read span).trans (numberFrame_framed _ _ _ _ _ _ _ stack))

/-- Both method epilogues can still load their frame pointers and links. -/
theorem Numbered.links (result : Numbered p protect m old vm main bp ra buf op n out)
    (regions : NumberLive live protect old vm main)
    (clear : Clear old vm 440) (item : DisjointRead main 24 (child old) 440) :
    readLE out (child old + 32) 8 = child old + 112 ∧
    readLE out (child old + 40) 8 = btcdAMD64ExecuteOpcodeBase + 624 ∧
    readLE out (child old + 112) 8 = child old + 368 ∧
    readLE out (child old + 120) 8 = btcdAMD64EngineStepBase + 331 := by
  simp (disch := decide) only [result.caller regions clear item]
  obtain ⟨base, link, _, frame, ret⟩ := jumpStores_links m (child old) vm bp ra op
  exact ⟨base, link, frame, ret⟩

/-- The outer Step and wrapper slots survive the push. -/
theorem Numbered.saved (result : Numbered p protect m old vm main bp ra buf op n out)
    (regions : NumberLive live protect old vm main)
    (clear : Clear old vm 440) (item : DisjointRead main 24 (child old) 440) :
    SavedCalls out (child old) vm bp ra := by
  simp (disch := decide) only [SavedCalls, result.caller regions clear item]
  exact handler_saved (separate clear) m bp ra op

end BtcLean.Impl.ISA.X86.Execute
