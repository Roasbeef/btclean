import BtcLean.Impl.ISA.RV64.ExecutePushFinish

/-!
  # Loading the second script header in Step

  Checked claims:
  * The first script skips the P2SH and witness branches.
  * Step advances to index one, resets the code separator and loads the locking slice.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}
  {tokens : List Script.Token} {out : Memory} {pk : List UInt8}

/-- A plain unlocking script skips the P2SH and witness paths. -/
theorem plainUnlocking (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (ptr : r 10 = vm) (first : readLE m (vm + 152) 8 = 0)
    (plain : readLE m (vm + 82) 1 = 0) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 302, r, m⟩ (fun t =>
      t.pc = btcdRV64EngineStepBase + 806 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 5 = 0 ∧ t.regs 10 = vm ∧ t.mem = m) := by
  rv_block mapped
  rw [ptr, first]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rw [ptr, plain]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  rv_block mapped
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, ptr, rfl⟩

/-- Step loads the second header through the script pair in the engine
and sees a nonempty locking script at index one. -/
theorem nextScript (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (safe : DisjointRead vm 440 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (read : Span p.readable vm 440) (write : Span p.writable vm 440)
    (align : vm.toNat % 8 = 0) (ptr : r 10 = vm)
    (pairPtr : readLE m (vm + 128) 8 = pair)
    (head : readLE m (pair + 32) 8 = len) (notEmpty : len ≠ 0)
    (separate : DisjointRead vm 440 pair 48)
    (array : Span p.readable pair 48) (aligned : pair.toNat % 8 = 0)
    (first : r 5 = 0) (size : readLE m (vm + 136) 8 = 2) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 806, r, m⟩ (fun t =>
      t.pc = btcdRV64EngineStepBase + 862 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 5 = vm ∧ t.regs 8 = 24 ∧ t.mem = storeLE 8 m (vm + 152) 1) := by
  simp only [BitVec.ofNat_eq_ofNat] at size
  rv_block mapped
  simp only [ptr, first, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have image := mapped.afterStore 8 1 (safe.storeField 152 8 (by decide))
  rv_block image
  simp (disch := decide) only [ptr, DisjointRead.read_field, BitVec.ofNat_eq_ofNat,
    Scan.read_eight, size]
  iterate 2 refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block image
  rv_block image
  simp (disch := decide) only [DisjointRead.read_field]
  have header : readLE (storeLE 8 m (vm + 152) 1) (pair + 32) 8 = len :=
    (((separate.storeField 152 8 (by decide)).field 32 8 (by decide)).read_store _ _).trans head
  erw [pairPtr, header]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  refine ⟨Spend.rvSlot (off := 32) array aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by simpa using notEmpty)]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The two-script engine has another script at index one. -/
theorem selectLocking (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (safe : DisjointRead vm 440 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (read : Span p.readable vm 440) (write : Span p.writable vm 440)
    (align : vm.toNat % 8 = 0) (width : r 8 = 24)
    (pairPtr : readLE m (vm + 128) 8 = pair) (zero : readLE m (vm + 80) 2 = 0)
    (header : SliceAt m (pair + 24) data len cap)
    (separate : DisjointRead vm 440 pair 48)
    (array : Span p.readable pair 48) (aligned : pair.toNat % 8 = 0)
    (first : r 5 = vm) (size : readLE m (vm + 136) 8 = 2)
    (idx : readLE m (vm + 152) 8 = 1) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 862, r, m⟩ (fun t =>
      t.pc = btcdRV64EngineStepBase + 982 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 5 = 0 ∧ t.regs 9 = 0 ∧ t.regs 10 = 0 ∧
      t.regs 7 = data ∧ t.regs 8 = len ∧ t.regs 6 = cap ∧
      t.mem = storeLE 8 m (vm + 168) 0) := by
  rv_block mapped
  simp only [first, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have last := mapped.afterStore 8 0 (safe.storeField 168 8 (by decide))
  rv_block last
  simp (disch := decide) only [first, DisjointRead.read_field, size, idx]
  iterate 2 refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block last
  rv_block last
  simp (disch := decide) only [first, width, DisjointRead.read_field, pairPtr, zero,
    show (1 : Word) * 24 = 24 by decide, ← BitVec.add_assoc 24 pair, BitVec.add_comm 24 pair]
  have half : DataAccess p.readable (vm + 80) 2 := by
    have a := (Spend.rvSlot (off := 80) (n := 8) read align (by decide)
      (by decide) (by decide)).1
    exact ⟨by omega, read.field 80 2 (by decide)⟩
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), half, ?_⟩
  refine ⟨Spend.rvSlot (off := 24) array aligned (by decide) (by decide) (by decide), ?_⟩
  rw [BitVec.add_assoc pair 24 8, BitVec.add_assoc pair 24 16]
  refine ⟨Spend.rvSlot (off := 32) array aligned (by decide) (by decide) (by decide), ?_⟩
  refine ⟨Spend.rvSlot (off := 40) array aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block last
  have keep (off : Word) (fits : off.toNat + 8 ≤ 48) :
      readLE (storeLE 8 m (vm + 168) 0) (pair + off) 8 = readLE m (pair + off) 8 :=
    (DisjointRead.read_store
      (by simpa using (separate.storeField 168 8 (by decide)).field off.toNat 8 fits) _ _)
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, rfl⟩
  · exact (keep 24 (by decide)).trans (by simpa using header.1)
  · exact (keep 32 (by decide)).trans (by simpa [BitVec.add_assoc] using header.2.1)
  · exact (keep 40 (by decide)).trans (by simpa [BitVec.add_assoc] using header.2.2)

end BtcLean.Impl.ISA.RV64.Execute
