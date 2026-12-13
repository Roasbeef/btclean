import BtcLean.Impl.ISA.RV64.ExecutePositive

/-!
  # The RV64 Step frame after a positive push

  The new payload lies outside the suspended frames. Each saved
  caller word and every engine field used for the script-end
  checks therefore has the value left by the caller or tokenizer.

  Checked claims:
  * The caller links and receiver slots survive the push.
  * The positive push changes only the engine's stack depth field.
  * The script index and stack counts are ready for the end test.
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

/-- The Step frame starts 176 bytes above the dispatcher stack pointer. -/
theorem stepOffset (old : Word) : dispatchBase old + 176 = base old := by
  unfold dispatchBase base
  rw [BitVec.add_assoc]
  rfl

/-- The suspended Step frame is live across the byte allocation. -/
theorem NumberLive.step (regions : NumberLive live protect old vm main) :
    Span protect (base old) 296 := by
  rw [← stepOffset]
  exact regions.stack.field 176 296 (by decide)

/-- Each saved link and receiver slot remains unchanged from the Step prologue. -/
theorem Numbered.slot (result : Numbered p protect m old vm main ra buf op n out)
    (regions : NumberLive live protect old vm main) (clear : Clear old vm 440)
    (item : Clear old main 24) {off : Word}
    (used : off = 0 ∨ off = 256 ∨ off = 264 ∨ off = 280 ∨ off = 288) :
    readLE out (base old + off) 8 =
      readLE (stepStores (saved m (base old) vm ra) (base old) vm) (base old + off) 8 := by
  obtain ⟨storage, heap, keep, rfl⟩ := result
  have fits : off.toNat + 8 ≤ 296 := by
    rcases used with rfl | rfl | rfl | rfl | rfl <;> decide
  have outside : DisjointRead vm 440 (base old + off) 8 := by
    simpa using (separate clear).1.flip.field off.toNat 8 fits
  have mainSlot : DisjointRead main 24 (base old + off) 8 := by
    simpa using (separate item).1.flip.field off.toNat 8 fits
  have spill : DisjointRead (opcodeBase old + 96) 8 (base old + off) 8 := by
    unfold opcodeBase base
    rw [BitVec.add_assoc, BitVec.add_assoc]
    apply DisjointRead.atOffsets
    rcases used with rfl | rfl | rfl | rfl | rfl <;> decide
  have caller : DisjointRead (opcodeBase old + 0) 8 (base old + off) 8 := by
    unfold opcodeBase base
    rw [BitVec.add_assoc, BitVec.add_assoc]
    apply DisjointRead.atOffsets
    rcases used with rfl | rfl | rfl | rfl | rfl <;> decide
  have args : DisjointRead (dispatchBase old) 136 (base old + off) 8 := by
    unfold dispatchBase base
    rw [BitVec.add_assoc]
    apply DisjointRead.atOffsets
    rcases used with rfl | rfl | rfl | rfl | rfl <;> decide
  have slot : Apart (Next.frame (base old)) (base old + off) 8 := by
    simpa using (below (base old)).field off.toNat 8 fits
  have inner : DisjointRead (numberBase old) 144 (base old + off) 8 := by
    unfold numberBase
    rw [← stepOffset, BitVec.add_assoc]
    apply DisjointRead.atOffsets
    rcases used with rfl | rfl | rfl | rfl | rfl <;> decide
  have liveSlot : Span protect (base old + off) 8 := by
    simpa using regions.step.field off.toNat 8 fits
  exact (numbered_read (storage.apart liveSlot) (outside.storeField 296 8 (by decide))
    mainSlot heap n).trans ((keep.read liveSlot).trans
      ((numberFrame_framed _ _ _ _ _ _ _ inner).trans
        ((dispatchStores_framed _ _ _ _ _ _ args).trans ((spill.read_store _ _).trans
          ((caller.read_store _ _).trans (afterNext_read slot (outside.storeField 176 88
            (by decide)) _ _))))))

/-- All five saved words are present when the opcode returns. -/
theorem Numbered.saved (result : Numbered p protect m old vm main ra buf op n out)
    (regions : NumberLive live protect old vm main) (clear : Clear old vm 440)
    (item : Clear old main 24) : SavedCalls out (base old) vm ra := by
  simp (disch := decide) only [SavedCalls, result.slot regions clear item]
  obtain ⟨outer, wrapper, receiver, loop, ptr, _⟩ := step_slots m (base old) vm ra
  exact ⟨loop, wrapper, ptr, outer, receiver⟩

/-- A field outside the depth word retains its value after the tokenizer. -/
theorem Numbered.engine (result : Numbered p protect s.mem old vm main ra buf op n out)
    (regions : NumberLive live protect old vm main)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (frame : NumberStack p live old vm main)
    {off : Word} {k : Nat} (fits : off.toNat + k ≤ 440)
    (away : ∀ i : Fin k, 8 ≤ (off + BitVec.ofNat 64 i.val - 296).toNat) :
    readLE out (vm + off) k =
      readLE (opcodeMemory s.mem (base old) vm ra op) (vm + off) k := by
  obtain ⟨storage, heap, keep, rfl⟩ := result
  have item := (itemEngine h).field off.toNat k fits
  have span := regions.engine.field off.toNat k fits
  have outer := (clear.field fits).2.1.storeField 56 104 (by decide)
  simp only [BitVec.ofNat_toNat] at item span
  exact (numbered_read (storage.apart span) (DisjointRead.atOffsets vm away) item heap n).trans
    ((regions.field frame keep fits).trans (opcodeStores_framed _ _ _ _ _ _ outer))

/-- An engine field outside the tokenizer and depth word retains
its original value from the constructor. -/
theorem Numbered.original (result : Numbered p protect s.mem old vm main ra buf op n out)
    (regions : NumberLive live protect old vm main)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (frame : NumberStack p live old vm main)
    {off : Word} {k : Nat} (fits : off.toNat + k ≤ 440)
    (depth : ∀ i : Fin k, 8 ≤ (off + BitVec.ofNat 64 i.val - 296).toNat)
    (token : ∀ i : Fin k, 88 ≤ (off + BitVec.ofNat 64 i.val - 176).toNat) :
    readLE out (vm + off) k =
      readLE (completed m vm pair script 0 cap r main alt) (vm + off) k := by
  obtain ⟨stack, slot⟩ := separate (clear.field fits)
  exact (result.engine regions h clear frame fits depth).trans
    ((afterNext_read slot (DisjointRead.atOffsets vm token) _ _).trans
      ((prefix_framed _ _ _ _ _ _ stack).trans ((returnedFrame h).bytes.read off k fits)))

/-- The engine is still on script one. The opcode index, alternate
stack depth and conditional stack depth are all zero. -/
theorem Numbered.counts (result : Numbered p protect s.mem old vm main ra buf op n out)
    (regions : NumberLive live protect old vm main)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (frame : NumberStack p live old vm main) :
    Plain out vm 1 ∧ readLE out (vm + 160) 8 = 0 ∧ readLE out (vm + 328) 8 = 0 ∧
      readLE out (vm + 360) 8 = 0 := by
  simp (disch := decide) only [Plain, result.original regions h clear frame, completed,
    txCopy, List.foldl_cons, List.foldl_nil, tokenModel, tokenizer, tokenFields, stacksModel,
    mainModel, stackStores, scriptsModel, assigned, ite_true, eq_self, NewEngine.fields,
    BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, DisjointRead.read_field, Scan.read_eight]
  simp [readLE]

end BtcLean.Impl.ISA.RV64.Execute
