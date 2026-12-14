import BtcLean.Impl.ISA.X86.ExecuteHashRequest

/-!
  # The x86-64 hash caller frame at runtime.newobject

  Checked claims:
  * The slice, engine and both caller links have the expected addresses.
  * The depth has decreased by one. All reads outside that field and
    the scratch frame survive.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len cap : Word} {d : Nat}

open BtcLean.Impl.Btcd.RiscV (readLE_store64)

variable {s t : State}

private theorem staged (m : Memory) (sp ptr len cap : Word) :
    Framed m (hashRequest m sp ptr len cap) sp 448 := by
  unfold hashRequest
  iterate 4
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The linked pop and setup for the allocation preserve every
read outside the one depth field and the scratch frame. -/
theorem HashBeforeNew.keep (run : HashBeforeNew p sp vm ptr len cap d s t)
    {x : Word} {n : Nat} (scratch : DisjointRead sp 448 x n)
    (depth : DisjointRead (vm + 296) 8 x n) : readLE t.mem x n = readLE s.mem x n := by
  erw [run.memory, hashOutput, staged _ _ _ _ _ _ _ scratch, nippedWith, depth.read_store,
    (scratch.storeField 280 8 (by decide)).read_store, hashStores_framed _ _ _ _ _ _ scratch]

/-- The previously allocated main array now ends one item sooner.
Its data pointer and capacity are unchanged. -/
theorem HashBeforeNew.head (run : HashBeforeNew p sp vm ptr len cap d s t)
    (apart : DisjointRead sp 448 vm 440)
    (start : SliceAt s.mem (vm + 288) main (word (d + 1)) 1003) :
    SliceAt t.mem (vm + 288) main (word d) 1003 := by
  simp only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd] at start ⊢
  refine ⟨(run.keep (apart.field 288 8 (by decide))
      (DisjointRead.atOffsets vm (dst := 296) (src := 288) (by decide))).trans start.1, ?_,
    (run.keep (apart.field 304 8 (by decide))
      (DisjointRead.atOffsets vm (dst := 296) (src := 304) (by decide))).trans start.2.2⟩
  rw [run.memory, hashOutput]
  exact (staged _ _ _ _ _ _ _ (apart.field 296 8 (by decide))).trans (readLE_store64 _ _ _)

/-- Both links, the saved dispatcher BP and engine, and the three
words returned by nipN are present when the allocator is called. -/
theorem HashBeforeNew.saved (run : HashBeforeNew p sp vm ptr len cap d s t)
    (apart : DisjointRead sp 448 vm 440) :
    readLE t.mem (sp + 288) 8 = btcdAMD64OpcodeHash160Base + 78 ∧
    readLE t.mem (sp + 360) 8 = len ∧ readLE t.mem (sp + 368) 8 = cap ∧
    readLE t.mem (sp + 376) 8 = ptr ∧ readLE t.mem (sp + 392) 8 = s.regs 5 ∧
    readLE t.mem (sp + 400) 8 = readLE s.mem (sp + 400) 8 ∧
    readLE t.mem (sp + 440) 8 = vm := by
  have gap := apart.flip.storeField 296 8 (by decide)
  rw [run.memory]
  simp (disch := decide) only [hashOutput, hashRequest, nippedWith, DisjointRead.read_field,
    readLE_store64, true_and]
  have away {k : Word} (h : DisjointRead (vm + 296) 8 (sp + k) 8) :=
    h.read_store (storeLE 8 (hashStores s.mem sp (s.regs 5) vm) (sp + 280) (sp + 392)) (word d)
  rw [away (k := 392) (gap.field 392 8 (by decide)), away (k := 400) (gap.field 400 8 (by decide)),
    away (k := 440) (gap.field 440 8 (by decide))]
  simp (disch := decide) only [hashStores, DisjointRead.read_field, readLE_store64, and_self]

end BtcLean.Impl.ISA.X86.Execute
