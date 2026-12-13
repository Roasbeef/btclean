import BtcLean.Impl.ISA.X86.ExecuteZeroPush
import BtcLean.Impl.ISA.RV64.ExecuteZeroFrame

/-!
  # The x86-64 stack and engine at the first OP_0

  The dispatcher's argument spills miss the engine. An explicit
  separation condition on the first item excludes overlap with the
  execution stack. The allocation contract supplies its separation
  from the engine and live caller objects.

  Checked claims:
  * The main stack starts empty at the handler.
  * The OP_0 push leaves both links and frame pointers intact.
  * The first entry becomes a nil slice at depth one.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.RV64.Execute (itemApart pushedZero pushedZero_read pushedZero_fields)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {old fs vm pair script cap main alt : Word} {s : State}

/-- The handler sees the original engine fields outside the embedded tokenizer. -/
theorem handlerMemory_read {off : Word} {n : Nat}
    (clear : Clear old vm 440) (fits : off.toNat + n ≤ 440)
    (sep : DisjointRead (vm + 176) 88 (vm + off) n) (heap : Memory) (bp ra : Word) (op : UInt8) :
    readLE (handlerMemory heap (child old) vm bp ra op) (vm + off) n =
      readLE heap (vm + off) n := by
  have frame : DisjointRead (child old) 440 (vm + off) n := by
    simpa using (separate clear).field off.toNat n fits
  have slot := frame.storeField 40 8 (by decide)
  exact (jumpStores_framed _ _ _ _ _ frame).trans ((slot.read_store _ _).trans
    (checkMemory_read clear fits sep heap bp ra op))

/-- The first handler inherits a zero length and capacity 1003
from the constructor's main stack. -/
theorem handlerEmpty (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (ra : Word) (op : UInt8) :
    SliceAt (handlerMemory s.mem (child old) vm (r 5) ra op) (vm + 288) main 0 1003 := by
  have keep (off : Word) (fits : off.toNat + 8 ≤ 440)
      (sep : ∀ i : Fin 8, 88 ≤ (off + BitVec.ofNat 64 i.val - 176).toNat) :=
    handlerMemory_read clear fits (DisjointRead.atOffsets vm sep) s.mem (r 5) ra op
  simp (disch := decide) only [SliceAt, BitVec.add_assoc, keep]
  simpa only [SliceAt, BitVec.add_assoc] using h.headers.2.2.1

/-- The exact memory after the inlined push. -/
def afterZero (heap : Memory) (sp vm main bp ra : Word) : Memory :=
  pushedZero (handlerMemory heap sp vm bp ra 0) vm main

/-- Both saved frame pointers and links survive the writes to
the engine and first stack slot. -/
theorem afterZero_links (clear : Clear old vm 440) (item : DisjointRead main 24 (child old) 440)
    (m : Memory) (bp ra : Word) :
    let out := afterZero m (child old) vm main bp ra
    readLE out (child old + 32) 8 = child old + 112 ∧
    readLE out (child old + 40) 8 = btcdAMD64ExecuteOpcodeBase + 624 ∧
    readLE out (child old + 112) 8 = child old + 368 ∧
    readLE out (child old + 120) 8 = btcdAMD64EngineStepBase + 331 := by
  have depth := (separate clear).flip.storeField 296 8 (by decide)
  have keep (off : Word) (fits : off.toNat + 8 ≤ 440) :
      readLE (afterZero m (child old) vm main bp ra) (child old + off) 8 =
        readLE (handlerMemory m (child old) vm bp ra 0) (child old + off) 8 :=
    pushedZero_read (by simpa using depth.field off.toNat 8 fits)
      (by simpa using item.field off.toNat 8 fits) _
  simp (disch := decide) only [keep]
  obtain ⟨base, link, _, frame, ret⟩ := jumpStores_links m (child old) vm bp ra 0
  exact ⟨base, link, frame, ret⟩

/-- The first slot is separate from the engine by the main allocation
contract. The completed push leaves a single empty item. -/
theorem afterZero_fields (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (ra : Word) :
    let out := afterZero s.mem (child old) vm main (r 5) ra
    SliceAt out (vm + 288) main 1 1003 ∧ SliceAt out main 0 0 0 := by
  have data := returnedFrame h
  have ⟨_, _, _, _, _, _, _, _, _, _, _, items, _, _⟩ := h
  have sep := items.apart (data.engine.protectedSpan.mono fun _ h => Or.inl h)
  exact pushedZero_fields _ (handlerEmpty h clear ra 0)
    (by simpa using sep.storeField 0 24 (by decide))

/-- The first push leaves the caller's live reads outside the old
frame intact. -/
theorem afterZero_kept (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (free : StackClear live old) (ra : Word) :
    Preserved live old 296 m (afterZero s.mem (child old) vm main (r 5) ra) := by
  intro a n alive outside
  have data := returnedFrame h
  have ⟨_, _, _, _, _, _, _, _, _, _, _, items, _, _⟩ := h
  have depth := (data.engine.apart alive).storeField 296 8 (by decide)
  have item := itemApart items alive
  exact (pushedZero_read depth item _).trans
    (handlerMemory_kept free data.kept data.engine (r 5) ra 0 a n alive outside)

end BtcLean.Impl.ISA.X86.Execute
