import BtcLean.Impl.ISA.RV64.ExecuteDupEffects

/-!
  # Preserving the two callers and earlier items across RV64 OP_DUP

  The current top supplies the input words. The next slot receives
  those same words, and no earlier header changes.

  Checked claims:
  * Saved Step and Execute words keep their earlier values.
  * All prior slots and the new slot are represented at the updated depth.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index value : Word} {step u w : State}

variable {raw : Word}

/-- The nested helper, dispatcher and opcode stores preserve Step's
link and the four suspended caller slots. -/
theorem dupSaved (h : PushStack p sp vm main d n)
    (clear : DisjointRead (sp + 176) 296 vm 440)
    (array : DisjointRead (sp + 176) 296 main (24 * n))
    (calls : SavedCalls m (sp + 176) vm ra) (raw : Word) (count : Nat)
    (value len cap : Word) :
    SavedCalls (dupMemory m sp vm main raw count d value len cap) (sp + 176) vm ra := by
  have room := h.space
  have sep := (array.field (24 * d) 24 (by omega)).flip
  have keep (off : Word)
      (used : off = 0 ∨ off = 256 ∨ off = 264 ∨ off = 280 ∨ off = 288) :
      readLE (dupMemory m sp vm main raw count d value len cap) (sp + 176 + off) 8 =
        readLE m (sp + 176 + off) 8 := by
    have fits : off.toNat + 8 ≤ 296 := by rcases used with rfl | rfl | rfl | rfl | rfl <;> decide
    have eng : DisjointRead vm 440 (sp + 176 + off) 8 := by
      simpa using clear.flip.field off.toNat 8 fits
    have item : DisjointRead (StackPush.slot main d) 24 (sp + 176 + off) 8 := by
      simpa [StackPush.slot, word] using sep.field off.toNat 8 fits
    have deep : DisjointRead (dupBase sp) 156 (sp + 176 + off) 8 := by
      rw [BitVec.add_assoc]
      apply DisjointRead.atOffsets
      rcases used with rfl | rfl | rfl | rfl | rfl <;> decide
    unfold dupMemory beforeDup
    refine (StackPush.read (eng.storeField 296 8 (by decide)) item _ _ _ _).trans ?_
    refine (dupSpills_framed _ _ _ _ _ _ deep).trans ?_
    have below : DisjointRead sp 136 (sp + 176 + off) 8 := by
      rw [BitVec.add_assoc]
      suffices DisjointRead (sp + 0) 136 (sp + (176 + off)) 8 by simpa using this
      apply DisjointRead.atOffsets
      rcases used with rfl | rfl | rfl | rfl | rfl <;> decide
    refine (dispatchStores_framed _ _ _ _ _ _ below).trans ?_
    unfold dupCharged
    refine ((eng.storeField 376 8 (by decide)).read_store _ _).trans ?_
    rcases used with rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [opcodeStores, BitVec.add_assoc, BitVec.reduceAdd,
        BitVec.ofNat_eq_ofNat, DisjointRead.read_field]
  simp (disch := decide) only [SavedCalls, keep]
  exact calls

/-- Every previously occupied slot reads back at the same index. -/
theorem dupPrior (h : PushStack p sp vm main d n) (deep : DupFrame p sp vm main n)
    (m : Memory) (raw : Word) (count : Nat) (value len cap : Word) :
    PriorSlots main d m (dupMemory m sp vm main raw count d value len cap) := by
  have prev := StackPush.previous main h.space (by have := h.items.1; omega)
  intro i hi off fits
  have slot {a : Word} {k : Nat} (gap : DisjointRead a k main (24 * n)) :
      DisjointRead a k (StackPush.slot main i + off) 8 := by
    have := h.space
    simpa [StackPush.slot, word] using
      (gap.field (24 * i) 24 (by omega)).field off.toNat 8 fits
  apply dupMemory_read (slot h.separate) (slot deep.away)
    (slot (h.away.storeField 376 8 (by decide))) (slot (h.away.storeField 296 8 (by decide)))
  simpa [StackPush.slot, word] using
    (prev.field (24 * i) 24 (by omega)).field off.toNat 8 fits

/-- Neither the prologue nor the counter store changes a disjoint header. -/
theorem dupCharged_slice (outer : DisjointRead sp 208 raw 24)
    (charge : DisjointRead (vm + 376) 8 raw 24)
    (head : SliceAt m raw value len cap) (data : Word) (count : Nat) :
    SliceAt (dupCharged m sp vm data count) raw value len cap := by
  have same (k : Nat) (fits : k + 8 ≤ 24) :=
    dupCharged_read (outer.field k 8 fits) (charge.field k 8 fits) m data count
  exact ⟨(same 0 (by decide)).trans head.1, (same 8 (by decide)).trans head.2.1,
    (same 16 (by decide)).trans head.2.2⟩

/-- The main stack has one more item, with the three supplied words
in the previously unused slot. The backing pointer and capacity remain. -/
theorem dupFields (h : PushStack p sp vm main d n) (deep : DupFrame p sp vm main n)
    (head : SliceAt m (vm + 288) main (word d) (word n))
    (raw : Word) (count : Nat) (value len cap : Word) :
    let out := dupMemory m sp vm main raw count d value len cap
    SliceAt out (vm + 288) main (word (d + 1)) (word n) ∧
      SliceAt out (StackPush.slot main d) value len cap := by
  have arg : DisjointRead sp 136 vm 440 := by simpa using h.clear.storeField 0 136 (by decide)
  have charged := dupCharged_slice (h.clear.field 288 24 (by decide))
    (show DisjointRead (vm + 376) 8 (vm + 288) 24 from DisjointRead.atOffsets vm (by decide))
    head raw count
  unfold dupMemory beforeDup
  exact StackPush.fields
    (dupSlice (dupSpills_framed _ _ _ _) (deep.clear.field 288 24 (by decide))
      (dupSlice (dispatchStores_framed _ _ _ _) (arg.field 288 24 (by decide)) charged))
    h.slot.2.2.2.1 value len cap

end BtcLean.Impl.ISA.RV64.Execute
