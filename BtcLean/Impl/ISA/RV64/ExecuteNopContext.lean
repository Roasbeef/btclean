import BtcLean.Impl.ISA.RV64.ExecuteNopFrame

/-!
  # Preserving the first operand across RV64 OP_NOP

  The dispatcher writes below Step, and the opcode method uses
  only a single argument spill in the Step frame. The launch of
  Step refreshed the receiver and its own link.

  Checked claims:
  * Step and its callers retain all saved links and receivers.
  * OP_NOP preserves the singleton stack item, plain engine state,
    depth checks and protected inputs.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old vm pair script cap main alt ra : Word} {s t : State} {pk : List UInt8}
  {respond : State → Option State} {op : UInt8}

/-- The second Step refreshes its own saved link and receiver.
Its callers' return addresses and receiver are still in place. -/
theorem LoopCalls.refreshed {sp : Word} (calls : LoopCalls heap sp vm ra) :
    SavedCalls (stepStores heap sp vm) sp vm ra := by
  simp (disch := decide) only [SavedCalls, stepStores, DisjointRead.read_field, Scan.read_eight]
  exact ⟨trivial, calls.1, trivial, calls.2.1, calls.2.2⟩

/-- A repeated Step refreshes its own two slots in the same way. -/
theorem SavedCalls.refreshed {sp : Word} (calls : SavedCalls heap sp vm ra) :
    SavedCalls (stepStores heap sp vm) sp vm ra :=
  LoopCalls.refreshed ⟨calls.2.1, calls.2.2.2.1, calls.2.2.2.2⟩

/-- Each slot Step and its callers read is outside both opcode
method writes, the count update and Next's writes. -/
theorem nopCountedAt_slot (k : Nat) {off : Word} (clear : Clear old vm 440)
    (used : off = 0 ∨ off = 256 ∨ off = 264 ∨ off = 280 ∨ off = 288) (heap : Memory) :
    readLE (nopCountedAt k heap old vm) (base old + off) 8 =
      readLE (stepStores heap (base old) vm) (base old + off) 8 := by
  have fits : off.toNat + 8 ≤ 296 := by
    rcases used with rfl | rfl | rfl | rfl | rfl <;> decide
  have outside : DisjointRead vm 440 (base old + off) 8 := by
    simpa using (separate clear).1.flip.field off.toNat 8 fits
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
  have slot : Apart (Next.frame (base old)) (base old + off) 8 := by
    simpa using (below (base old)).field off.toNat 8 fits
  exact ((outside.storeField 376 8 (by decide)).read_store _ _).trans
      ((spill.read_store _ _).trans ((caller.read_store _ _).trans
        (tokenStores_read slot (outside.storeField 176 88 (by decide)) _ _ _ _)))

/-- Each slot Step and its callers read is outside both opcode
method writes, the dispatcher, the count update and Next's writes. -/
theorem afterNopAt_slot (k : Nat) {off : Word} (clear : Clear old vm 440)
    (used : off = 0 ∨ off = 256 ∨ off = 264 ∨ off = 280 ∨ off = 288) (heap : Memory) :
    readLE (afterNopAt k heap old vm) (base old + off) 8 =
      readLE (stepStores heap (base old) vm) (base old + off) 8 := by
  have args : DisjointRead (dispatchBase old) 136 (base old + off) 8 := by
    unfold dispatchBase base
    rw [BitVec.add_assoc]
    apply DisjointRead.atOffsets
    rcases used with rfl | rfl | rfl | rfl | rfl <;> decide
  exact (dispatchStores_framed _ _ _ _ _ _ args).trans (nopCountedAt_slot k clear used heap)

/-- The first stack item and the listed engine fields are disjoint
from every OP_NOP store. The protected inputs remain available. -/
theorem SingletonData.throughNopAt {buf len capacity : Word} (k : Nat)
    (data : SingletonData live m old vm main ra buf len capacity heap)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440)
    (item : Clear old main 24) (apart : DisjointRead main 24 vm 440)
    (frame : DispatchStack p live old vm main) (free : StackClear live old) :
    SingletonData live m old vm main ra buf len capacity (afterNopAt k heap old vm) := by
  obtain ⟨calls, plain, head, elem, alt, depth, minimal, kept⟩ := data
  have field (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440)
      (count : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 376).toNat)
      (token : ∀ i : Fin n, 88 ≤ (off + BitVec.ofNat 64 i.val - 176).toNat) :
      readLE (afterNopAt k heap old vm) (vm + off) n = readLE heap (vm + off) n := by
    obtain ⟨stack, slot⟩ := separate (clear.field fits)
    exact (afterNopAt_read k clear frame fits count heap).trans
      ((tokenStores_read slot (DisjointRead.atOffsets vm token) _ _ _ _).trans
        (stepStores_framed _ _ _ _ _ stack))
  have keep (off : Word) (fits : off.toNat + 8 ≤ 24) :
      readLE (afterNopAt k heap old vm) (main + off) 8 = readLE heap (main + off) 8 := by
    have localFrame := (item.field fits).2.1.storeField 56 104 (by decide)
    obtain ⟨stack, slot⟩ := separate (item.field fits)
    have sep : DisjointRead vm 440 (main + off) 8 := by
      simpa using apart.flip.field off.toNat 8 fits
    have target : DisjointRead (dispatchBase old) 136 (main + off) 8 := by
      simpa using frame.item.field off.toNat 8 fits
    exact (dispatchStores_framed _ _ _ _ _ _ target).trans
      (((sep.storeField 376 8 (by decide)).read_store _ _).trans
        ((opcodeStores_framed _ _ _ _ _ _ localFrame).trans
          ((tokenStores_read slot (sep.storeField 176 88 (by decide)) _ _ _ _).trans
            (stepStores_framed _ _ _ _ _ stack))))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, (nopAt_kept k free kept engine frame).2.2.2⟩
  · simp (disch := decide) only [SavedCalls, afterNopAt_slot k clear]
    exact calls.refreshed
  · simp (disch := decide) only [Plain, field]
    exact plain
  · simp (disch := decide) only [SliceAt, BitVec.add_assoc, field]
    simpa only [SliceAt, BitVec.add_assoc] using head
  · simp (disch := decide) only [SliceAt, keep]
    exact elem
  · exact (field _ _ (by decide) (by decide) (by decide)).trans alt
  · exact (field _ _ (by decide) (by decide) (by decide)).trans depth
  exact (field _ _ (by decide) (by decide) (by decide)).trans minimal

/-- A NOP preserves the nil slice, plain engine fields, callers and
protected inputs when the preceding push was OP_0. -/
theorem StepData.throughNopAt (k : Nat)
    (data : StepData live m old vm main ra heap)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440)
    (item : Clear old main 24) (apart : DisjointRead main 24 vm 440)
    (frame : DispatchStack p live old vm main) (free : StackClear live old) :
    StepData live m old vm main ra (afterNopAt k heap old vm) := by
  exact SingletonData.throughNopAt k data engine clear item apart frame free

/-- Each slot Step and its callers read is outside both opcode
method writes, the dispatcher, the count update and Next's writes. -/
theorem afterNop_slot {off : Word} (clear : Clear old vm 440)
    (used : off = 0 ∨ off = 256 ∨ off = 264 ∨ off = 280 ∨ off = 288) (heap : Memory) :
    readLE (afterNop heap old vm) (base old + off) 8 =
      readLE (stepStores heap (base old) vm) (base old + off) 8 :=
  afterNopAt_slot 0 clear used heap

/-- The first stack item and the listed engine fields are disjoint
from every OP_NOP store. The protected inputs remain available. -/
theorem StepData.throughNop (data : StepData live m old vm main ra heap)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440)
    (item : Clear old main 24) (apart : DisjointRead main 24 vm 440)
    (frame : DispatchStack p live old vm main) (free : StackClear live old) :
    StepData live m old vm main ra (afterNop heap old vm) :=
  data.throughNopAt 0 engine clear item apart frame free

end BtcLean.Impl.ISA.RV64.Execute
