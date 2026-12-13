import BtcLean.Impl.ISA.RV64.ExecuteNumberResult

/-!
  # The caller frames after an RV64 number push

  The encoder uses two outgoing argument slots above the
  dispatcher link. Neither store reaches the opcode link.
  The allocator and the final byte and header stores respect both.

  Checked claims:
  * The final stack has one slice containing the encoded number.
  * Both saved links and the original live inputs survive the push.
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
  {respond : State → Option State} {buf : Word} {n : Nat} {op : UInt8} {out : Memory}

/-- The depth, item header and encoded byte are readable after PushInt. -/
theorem Numbered.fields (result : Numbered p protect s.mem old vm main ra buf op n out)
    (regions : NumberLive live protect old vm main)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (frame : NumberStack p live old vm main) (hi : n ≤ 16) :
    SliceAt out (vm + 288) main 1 1003 ∧ SliceAt out main buf 1 9 ∧
      readLE out buf 1 = BitVec.ofNat 64 n := by
  obtain ⟨storage, heap, keep, rfl⟩ := result
  exact numbered_fields storage regions.engine regions.item (itemEngine h)
    (regions.empty h clear frame keep) hi

/-- The new buffer, depth and item stores miss the original protected
ranges outside the constructor frame. -/
theorem Numbered.kept (result : Numbered p protect s.mem old vm main ra buf op n out)
    (regions : NumberLive live protect old vm main)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (free : StackClear live old) (frame : NumberStack p live old vm main) :
    Preserved live old 296 m out := by
  obtain ⟨storage, heap, keep, rfl⟩ := result
  intro a k span sep
  have payload := storage.apart (span.mono regions.original)
  have depth := ((returnedFrame h).engine.apart span).storeField 296 8 (by decide)
  have item := itemApart h.2.2.2.2.2.2.2.1 span
  exact (numbered_read payload depth item heap n).trans
    (regions.kept h free frame keep a k span sep)

/-- The protected dispatcher words keep their post-prologue values
across the allocation and the push. -/
theorem Numbered.caller (result : Numbered p protect m old vm main ra buf op n out)
    (regions : NumberLive live protect old vm main)
    (frame : NumberStack p live old vm main) {off : Word} (fits : off.toNat + 8 ≤ 136) :
    readLE out (dispatchBase old + off) 8 =
      readLE (numberHeap m old vm ra op n) (dispatchBase old + off) 8 := by
  obtain ⟨storage, heap, keep, rfl⟩ := result
  have span := regions.stack.field off.toNat 8 (by omega)
  have depth := (frame.caller.engine.flip.storeField 296 8 (by decide)).field off.toNat 8 fits
  have item := frame.caller.item.flip.field off.toNat 8 fits
  simp only [BitVec.ofNat_toNat] at span depth item
  exact (numbered_read (storage.apart span) depth item heap n).trans (keep.read span)

/-- Neither of the two PushInt spills touches the dispatcher's
saved return link or the opcode method's original link. -/
theorem numberHeap_links (m : Memory) (old vm ra : Word) (op : UInt8) (n : Nat) :
    let heap := numberHeap m old vm ra op n
    readLE heap (dispatchBase old) 8 = btcdRV64ExecuteOpcodeBase + 690 ∧
      readLE heap (opcodeBase old) 8 = btcdRV64EngineStepBase + 214 := by
  dsimp only
  constructor
  · unfold numberHeap numberFrame
    rw [← number_top]
    simp (disch := decide) only [DisjointRead.read_field]
    rw [number_top]
    suffices readLE (numberEntry m old vm ra op) (dispatchBase old + 0) 8 =
        btcdRV64ExecuteOpcodeBase + 690 by simpa using this
    simp (disch := decide) only [numberEntry, dispatchStores, DisjointRead.read_field,
      Scan.read_eight]
  unfold numberHeap
  have separate : DisjointRead (numberBase old) 144 (opcodeBase old) 8 := by
    unfold numberBase
    rw [← dispatch_top]
    exact DisjointRead.atOffsets _ (by decide)
  rw [numberFrame_framed _ _ _ _ _ _ _ separate]
  rw [← dispatch_top]
  simp (disch := decide) only [numberEntry, dispatchStores, DisjointRead.read_field]
  rw [dispatch_top]
  suffices readLE (dispatchMemory m old vm ra op) (opcodeBase old + 0) 8 =
      btcdRV64EngineStepBase + 214 by simpa using this
  simp (disch := decide) only [dispatchMemory, opcodeStores, DisjointRead.read_field,
    Scan.read_eight]

/-- Both saved links can be reloaded after the number push. -/
theorem Numbered.links (result : Numbered p protect m old vm main ra buf op n out)
    (regions : NumberLive live protect old vm main)
    (frame : NumberStack p live old vm main) :
    readLE out (dispatchBase old) 8 = btcdRV64ExecuteOpcodeBase + 690 ∧
      readLE out (opcodeBase old) 8 = btcdRV64EngineStepBase + 214 := by
  have a := result.caller regions frame (off := 0) (by decide)
  have b := result.caller regions frame (off := 104) (by decide)
  rw [dispatch_top] at b
  simpa using And.intro (a.trans (by simpa using (numberHeap_links m old vm ra op n).1))
    (b.trans (numberHeap_links m old vm ra op n).2)

end BtcLean.Impl.ISA.RV64.Execute
