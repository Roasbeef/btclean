import BtcLean.Impl.ISA.X86.ExecuteSwitchIndex

/-!
  # Selecting the second script at the linked Step transition

  Checked claims:
  * Index one lies inside the two-element header array.
  * A nonempty locking script with script version zero reaches
    the temporary tokenizer setup with the exact second slice.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed Fresh)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap out : Memory} {r : Nat → Word} {f : Flags}
  {sp vm pair fs data len cap : Word} {s t u : State}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The nonempty locking script is selected at index one. -/
theorem selectLock (mapped : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep m)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (safe : DisjointRead vm 440 btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (read : UserSpan p.readable vm 440) (write : UserSpan p.writable vm 440)
    (array : UserSpan p.readable pair 48) (apart : DisjointRead vm 440 pair 48)
    (ptr : r 0 = vm) (second : readLE m (vm + 152) 8 = 1)
    (headers : readLE m (vm + 128) 8 = pair) (size : readLE m (vm + 136) 8 = 2)
    (slice : SliceAt m (pair + 24) data len cap)
    (nonempty : len ≠ 0) (version : readLE m (vm + 80) 2 = 0) :
    CheckedArrives p ⟨btcdAMD64EngineStepBase + 1217, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64EngineStepBase + 1478 ∧ t.regs 4 = r 4 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 2 = 0 ∧ t.regs 0 = 0 ∧ t.regs 1 = 0 ∧
      t.regs 8 = data ∧ t.regs 9 = len ∧ t.regs 6 = cap ∧
      t.mem = storeLE 8 m (vm + 168) 0) := by
  have initial : Framed m m vm 440 := fun _ _ _ => rfl
  obtain ⟨src, length, capacity⟩ := slice
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at length capacity
  x86_block mapped
  simp only [zeroAdd, ptr, second, size]
  iterate 2 refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block mapped
  x86_block mapped
  simp only [zeroAdd, headers, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot array (by decide), ?_⟩
  rw [ite_eq_left (by simpa [length] using nonempty)]
  x86_block mapped
  simp only [zeroAdd]
  x86_execute_store mapped safe write
  rename_i image written
  simp (disch := decide) only [zeroAdd, DisjointRead.read_field, second, size]
  iterate 2 refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block image
  x86_block image
  simp (disch := decide) only [zeroAdd, DisjointRead.read_field, headers, version,
    BitVec.reduceAdd]
  iterate 2 refine ⟨Spend.xSlot read (by decide), ?_⟩
  iterate 3 refine ⟨Spend.xSlot array (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block image
  refine ⟨?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, rfl⟩
  · dsimp only
    decide
  · exact (((apart.storeField 168 8 (by decide)).field 24 8 (by decide)).read_store _ _).trans
      (by simpa using src)
  · exact (((apart.storeField 168 8 (by decide)).field 32 8 (by decide)).read_store _ _).trans
      length
  · exact (((apart.storeField 168 8 (by decide)).field 40 8 (by decide)).read_store _ _).trans
      capacity

end BtcLean.Impl.ISA.X86.Execute
