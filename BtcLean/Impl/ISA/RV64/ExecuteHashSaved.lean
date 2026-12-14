import BtcLean.Impl.ISA.RV64.ExecuteHashRequest

/-!
  # The saved OP_HASH160 slice and engine on RV64

  The handler writes three words for the removed slice. The
  callee touches one depth word in the engine, leaving both
  earlier items and their underlying payloads in place.

  Checked claims:
  * The live stack header retains the array and its capacity.
  * The original key slice, engine receiver and caller links are
    still available when newobject is called.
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


private theorem args (m : Memory) (sp value len cap : Word) :
    Framed m (hashArgs m sp value len cap) sp 296 := by
  unfold hashArgs
  iterate 3 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- Every read outside the joint spill area and the main depth is unchanged. -/
theorem HashRequest.keep (req : HashRequest p sp vm g value len cap d s w)
    {a : Word} (frame : DisjointRead sp 296 a n)
    (depth : DisjointRead (vm + 296#64) 8 a n) :
    readLE w.mem a n = readLE s.mem a n := by
  rw [req.mem, requestMemory, args _ _ _ _ _ _ _ frame]
  simp only [nippedAt, BitVec.add_assoc, BitVec.reduceAdd, depth.read_store]
  exact ((frame.storeField 0 8 (by decide)).read_store _ _).trans
    (hashSpills_framed _ _ _ _ _ _ frame)

/-- Popping a slice decreases length by one and preserves array pointer and capacity. -/
theorem HashRequest.head (req : HashRequest p sp vm g value len cap d s w)
    (gap : DisjointRead sp 296 vm 440)
    (initial : SliceAt s.mem (vm + 288) main (word (d + 1)) 1003) :
    SliceAt w.mem (vm + 288) main (word d) 1003 := by
  simp only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd] at initial ⊢
  refine ⟨(req.keep (gap.field 288 8 (by decide))
      (DisjointRead.atOffsets vm (dst := 296) (src := 288) (by decide))).trans initial.1, ?_,
    (req.keep (gap.field 304 8 (by decide))
      (DisjointRead.atOffsets vm (dst := 296) (src := 304) (by decide))).trans initial.2.2⟩
  rw [req.mem, requestMemory]
  exact (args _ _ _ _ _ _ _ (gap.field 296 8 (by decide))).trans (by
    simp only [nippedAt, BitVec.add_assoc, BitVec.reduceAdd, Scan.read_eight])

/-- The saved slice, engine, handler link and dispatcher link are
available at the runtime entry. -/
theorem HashRequest.saved (req : HashRequest p sp vm g value len cap d s w)
    (apart : DisjointRead sp 296 vm 440) :
    readLE w.mem (sp + 136) 8 = s.regs 1 ∧
    readLE w.mem (sp + 216) 8 = len ∧ readLE w.mem (sp + 224) 8 = cap ∧
    readLE w.mem (sp + 232) 8 = value ∧
    readLE w.mem (sp + 248) 8 = readLE s.mem (sp + 248) 8 ∧
    readLE w.mem (sp + 288) 8 = vm := by
  have gap := apart.flip.storeField 296 8 (by decide)
  rw [req.mem]
  simp (disch := decide) only [requestMemory, hashArgs, nippedAt, BitVec.add_assoc,
    BitVec.reduceAdd, DisjointRead.read_field, Scan.read_eight, true_and]
  have away {k : Word} (h : DisjointRead (vm + 296#64) 8 (sp + k) 8) :=
    h.read_store (storeLE 8 (hashSpills s.mem sp (s.regs 1) vm) (sp + 0)
      (btcdRV64OpcodeHash160Base + 60)) (word d)
  rw [away (k := 136) (gap.field 136 8 (by decide)), away (k := 248) (gap.field 248 8 (by decide)),
    away (k := 288) (gap.field 288 8 (by decide))]
  simp (disch := decide) only [hashSpills, DisjointRead.read_field, Scan.read_eight, and_self]

/-- Even the popped header in the backing store is unmodified by the depth change. -/
theorem HashRequest.slots (req : HashRequest p sp vm g value len cap d s w)
    (sep : DisjointRead sp 296 main (24 * n))
    (array : DisjointRead vm 440 main (24 * n)) :
    PriorSlots main n s.mem w.mem := by
  intro i hi off fits
  have slot {a : Word} {k : Nat} (gap : DisjointRead a k main (24 * n)) :
      DisjointRead a k (StackPush.slot main i + off) 8 := by
    simpa [StackPush.slot, word] using
      (gap.field (24 * i) 24 (by omega)).field off.toNat 8 fits
  exact req.keep (slot sep) (slot (array.storeField 296 8 (by decide)))

end BtcLean.Impl.ISA.RV64.Execute
