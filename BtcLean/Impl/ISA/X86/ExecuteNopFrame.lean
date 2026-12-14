import BtcLean.Impl.ISA.X86.ExecuteNop

/-!
  # Live data through OP_NOP and DropN

  The opcode method records one operation and saves the dispatch
  link. The dispatcher saves the receiver. The completion path
  updates the opcode index before calling DropN. Both paths
  preserve the singleton slice and the caller slots.

  Checked claims:
  * The two method prologues save their frame pointers and links.
  * The protected data needed after either call remains available.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead Apart readByte)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Execute (Plain)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap out : Memory}
  {r : Nat → Word} {old sp fs vm pair script cap main alt bp ra g : Word}
  {s t start : State} {f : Flags} {pk : List UInt8} {respond : State → Option State}

/-- The method pushes its link, then saves the parent frame and
the nil data pointer. -/
def nopInspect (heap : Memory) (sp : Word) : Memory :=
  opcodeStores (storeLE 8 heap (sp + 120) (btcdAMD64EngineStepBase + 331)) sp (sp + 368) 0

/-- The handler receives the updated count and the link to executeOpcode. -/
def nopOutputAt (heap : Memory) (sp vm : Word) (n : Nat) : Memory :=
  jumpStores (nopStoresAt (nopInspect heap sp) sp vm n) sp vm

/-- The dispatch handler inherits the operation count, both links
and the argument slots. -/
def nopOutput (heap : Memory) (sp vm : Word) : Memory :=
  nopOutputAt heap sp vm 1

/-- The opcode entry confines its three stores to the low 152 bytes. -/
theorem nopInspect_framed (heap : Memory) (sp : Word) :
    Framed heap (nopInspect heap sp) sp 152 := by
  unfold nopInspect opcodeStores
  iterate 3
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The handler prologue and dispatch link lie in the low 152 bytes. -/
theorem nopOutputAt_framed (total : Nat) (heap : Memory) (sp vm : Word) :
    Framed (storeLE 8 (nopInspect heap sp) (vm + 376) (word total))
      (nopOutputAt heap sp vm total) sp 152 := by
  unfold nopOutputAt jumpStores nopStoresAt
  iterate 6
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The method leaves reads outside its spills and counter unchanged. -/
theorem nopOutputAt_read (total : Nat) {a : Word} {n : Nat} (gap : DisjointRead sp 152 a n)
    (counter : DisjointRead (vm + 376) 8 a n) (heap : Memory) :
    readLE (nopOutputAt heap sp vm total) a n = readLE heap a n :=
  (nopOutputAt_framed total _ _ _ _ _ gap).trans
    ((counter.read_store _ _).trans (nopInspect_framed _ _ _ _ gap))

/-- The linked OP_NOP handler sees the new count and both pairs of
saved frame pointers and return links. -/
theorem nopOutputAt_links (total : Nat) (gap : DisjointRead sp 440 vm 440) (heap : Memory) :
    let out := nopOutputAt heap sp vm total
    readLE out (vm + 376) 8 = word total ∧ readLE out (sp + 32) 8 = sp + 112 ∧
      readLE out (sp + 40) 8 = btcdAMD64ExecuteOpcodeBase + 624 ∧
      readLE out (sp + 112) 8 = sp + 368 ∧
      readLE out (sp + 120) 8 = btcdAMD64EngineStepBase + 331 := by
  have count := gap.field 376 8 (by decide)
  have apart := gap.flip.storeField 376 8 (by decide)
  refine ⟨(nopOutputAt_framed total _ _ _ _ _ (fun i hi => le_trans (by decide : 152 ≤ 440)
    (count i hi))).trans (Scan.read_eight ..), ?_⟩
  simp (disch := decide) only [nopOutputAt, jumpStores, nopStoresAt, DisjointRead.read_field,
    Scan.read_eight, true_and]
  constructor
  · erw [(apart.field 112 8 (by decide)).read_store]
    simp (disch := decide) only [nopInspect, opcodeStores, DisjointRead.read_field]
    exact Scan.read_eight ..
  erw [(apart.field 120 8 (by decide)).read_store]
  simp (disch := decide) only [nopInspect, opcodeStores, DisjointRead.read_field]
  exact Scan.read_eight ..

/-- The handler prologue and dispatch link lie in the low 152 bytes. -/
theorem nopOutput_framed (heap : Memory) (sp vm : Word) :
    Framed (storeLE 8 (nopInspect heap sp) (vm + 376) 1) (nopOutput heap sp vm) sp 152 :=
  nopOutputAt_framed 1 heap sp vm

/-- The method leaves reads outside its spills and counter unchanged. -/
theorem nopOutput_read {a : Word} {n : Nat} (gap : DisjointRead sp 152 a n)
    (counter : DisjointRead (vm + 376) 8 a n) (heap : Memory) :
    readLE (nopOutput heap sp vm) a n = readLE heap a n :=
  nopOutputAt_read 1 gap counter heap

/-- The linked OP_NOP handler sees count one and both pairs of
saved frame pointers and return links. -/
theorem nopOutput_links (gap : DisjointRead sp 440 vm 440) (heap : Memory) :
    let out := nopOutput heap sp vm
    readLE out (vm + 376) 8 = 1 ∧ readLE out (sp + 32) 8 = sp + 112 ∧
      readLE out (sp + 40) 8 = btcdAMD64ExecuteOpcodeBase + 624 ∧
      readLE out (sp + 112) 8 = sp + 368 ∧
      readLE out (sp + 120) 8 = btcdAMD64EngineStepBase + 331 :=
  nopOutputAt_links 1 gap heap

/-- Separation from both counters and from the low 152 bytes of
scratch suffices to transport the saved calls and the single stack item. -/
theorem StepData.throughNopItem {buf len capacity : Word}
    (data : StepData live m old vm main bp ra buf len capacity 1 heap)
    (regions : DropLive live protect old vm main) (free : StackClear live old)
    (clear : Clear old vm 440) (item : DisjointRead main 24 (child old) 440)
    (obj : DisjointRead main 24 vm 440)
    (engine : ∀ a n, Span live a n → DisjointRead vm 440 a n)
    (keep : ∀ a n, Span protect a n → DisjointRead (child old) 152 a n →
      DisjointRead (vm + 160) 8 a n → DisjointRead (vm + 376) 8 a n →
      readLE out a n = readLE heap a n) :
    StepData live m old vm main bp ra buf len capacity 1 out := by
  obtain ⟨saved, plain, head, elem, prior⟩ := data
  have apart := separate clear
  have lower {a : Word} {n : Nat} (gap : DisjointRead (child old) 440 a n) :
      DisjointRead (child old) 152 a n := fun i hi => le_trans (by decide) (gap i hi)
  have same (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440)
      (idx : ∀ j : Fin n, 8 ≤ (off + BitVec.ofNat 64 j.val - 160).toNat)
      (count : ∀ j : Fin n, 8 ≤ (off + BitVec.ofNat 64 j.val - 376).toNat) :
      readLE out (vm + off) n = readLE heap (vm + off) n :=
    keep _ _ (by simpa using regions.engine.field off.toNat n fits)
      (lower (by simpa using apart.field off.toNat n fits))
      (DisjointRead.atOffsets vm idx) (DisjointRead.atOffsets vm count)
  refine ⟨saved.keep ?_, ?_, ?_, ?_, ?_⟩
  · intro off fits
    have gap : DisjointRead (child old + 0) 152 (child old + 368) 72 :=
      DisjointRead.atOffsets _ (by decide)
    simp at gap
    have upper := (apart.flip.field 368 72 (by decide)).field off 8 fits
    exact keep _ _ (regions.stack.field off 8 fits) (gap.field off 8 fits)
      (upper.storeField 160 8 (by decide)) (upper.storeField 376 8 (by decide))
  · simp (disch := decide) only [Plain, same]
    exact plain
  · simp (disch := decide) only [SliceAt, BitVec.add_assoc, same]
    simpa only [SliceAt, BitVec.add_assoc] using head
  · have field (off : Word) (fits : off.toNat + 8 ≤ 24) :
        readLE out (main + off) 8 = readLE heap (main + off) 8 := by
      have eng := obj.flip.field off.toNat 8 fits
      simp only [BitVec.ofNat_toNat] at eng
      exact keep _ _ (by simpa using regions.item.field off.toNat 8 fits)
        (lower (by simpa using item.flip.field off.toNat 8 fits))
        (eng.storeField 160 8 (by decide)) (eng.storeField 376 8 (by decide))
    simp (disch := decide) only [SliceAt, field]
    exact elem
  intro a k alive gap
  have eng := engine a k alive
  exact (keep _ _ (alive.mono regions.original) (lower (separate (free _ _ alive gap)))
    (eng.storeField 160 8 (by decide)) (eng.storeField 376 8 (by decide))).trans
      (prior _ _ alive gap)

/-- Separation from both counters and from the low 152 bytes of
scratch suffices to transport the saved calls and the nil item. -/
theorem StepData.throughNop (data : StepData live m old vm main bp ra 0 0 0 1 heap)
    (regions : DropLive live protect old vm main) (free : StackClear live old)
    (clear : Clear old vm 440) (item : DisjointRead main 24 (child old) 440)
    (obj : DisjointRead main 24 vm 440)
    (engine : ∀ a n, Span live a n → DisjointRead vm 440 a n)
    (keep : ∀ a n, Span protect a n → DisjointRead (child old) 152 a n →
      DisjointRead (vm + 160) 8 a n → DisjointRead (vm + 376) 8 a n →
      readLE out a n = readLE heap a n) :
    StepData live m old vm main bp ra 0 0 0 1 out := by
  exact data.throughNopItem regions free clear item obj engine keep

end BtcLean.Impl.ISA.X86.Execute
