import BtcLean.Impl.ISA.X86.VectorFrame
import BtcLean.Impl.ISA.X86.GetOpChecked
import BtcLean.Impl.ISA.Core.Storage
import BtcLean.Impl.ISA.EvalImages
import BtcLean.Impl.ISA.SpendImages

/-!
  # Short scripts in the linked x86-64 template checks

  The size discriminates both short inline scripts and short external
  scripts. The latter store the length plus 29. Neither helper needs
  a payload read for lengths zero through three.

  Checked claims:
  * The two helpers share the verifier's image bias.
  * Both return false on short scripts and restore the saved registers.
  * The canary and return address survive the private frame writes.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

variable {base sp fs data : Word} {r : Nat → Word} {m : Memory} {p : Permissions}
  {n : Nat} {f : Flags}

/-- Both relative calls reach the pinned template checks after relocation. -/
theorem shapeLocations (bias : Word) :
    let base := bias + coreAMD64VerifyScriptBase
    base + 0x65a0 = bias + coreAMD64IsPayToScriptHashBase ∧
    base + 0x6c60 = bias + coreAMD64IsWitnessProgramBase := by
  simp only [BitVec.add_assoc]
  exact ⟨rfl, rfl⟩

/-- The template check returns false to the caller and writes only
within its private frame. -/
def ShortReturn (r : Nat → Word) (m : Memory) (sp fs : Word) (n : Nat) (t : State) : Prop :=
  t.pc = readLE m (r 4) 8 ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧ t.regs 0 = 0 ∧
  Framed m t.mem sp n

private theorem linkGap (sp : Word) (n : Nat) (small : n ≤ 72) :
    DisjointRead sp n (sp + BitVec.ofNat 64 n) 8 := by
  intro i hi
  rw [BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel, BitVec.toNat_add,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The linked IsPayToScriptHash returns false on zero through three
script bytes. The only write is the canary spill in its private frame. -/
theorem shortP2SH (mapped : Mapped base coreAMD64IsPayToScriptHash m)
    (safe : DisjointRead sp 24 base coreAMD64IsPayToScriptHash.size)
    (read : UserSpan p.readable sp 32) (write : UserSpan p.writable sp 24)
    (stack : r 4 = sp + 24) (link : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (size : UserSpan p.readable (r 7 + 28) 4) (apart : DisjointRead sp 24 (r 7 + 28) 4)
    (layout : Core.Storage m (r 7) data n) (bound : n ≤ 3)
    (tls : UserSpan p.readable (fs + 40) 8) (key : DisjointRead sp 24 (fs + 40) 8)
    (ex : UserSpan p.executable base coreAMD64IsPayToScriptHash.size) :
    Returns p ⟨base, r, f, m, fs⟩ (ShortReturn r m sp fs 24) := by
  have initial : Framed m m sp 24 := fun _ _ _ => rfl
  have prefixRun : CheckedArrives p ⟨base, r, f, m, fs⟩ (fun t =>
      t.pc = base + 22 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
      (∀ j, j ≠ 0 → j ≠ 4 → t.regs j = r j) ∧ Framed m t.mem sp 24 ∧
      readLE t.mem (sp + 8#64) 8 = readLE m (fs + 40) 8) := by
    rw [← BitVec.add_zero base]
    x86_block mapped
    x86_frame stack
    refine ⟨tls, Spend.xSlot write (by decide), ?_⟩
    refine ⟨(ex.2 22 (by decide +kernel)).1, _, .refl, rfl, rfl, ?_, ?_,
      Framed.write (by decide) initial, Scan.read_eight ..⟩
    · exact VectorFrame.addZero _
    intro j x y
    simp [put_apply, x, y]
  obtain ⟨_, ⟨pc, rs, flags, heap, seg⟩, path, addr, thread, top, old, frame, saved⟩ := prefixRun
  dsimp only at addr thread top old frame saved
  subst pc seg
  have image := frame.mapped safe mapped
  have exec : Need (some p) (fun p => UserSpan p.executable base coreAMD64IsPayToScriptHash.size) :=
    Need.some.mpr ex
  apply Returns.prepend path
  change RunToRet (some p) _ _
  have miss {v : Word} (flags : Flags) :
      RunToRet (some p) ⟨base + 35, put rs 0 v, flags, heap, fs⟩ (ShortReturn r m sp fs 24) := by
    x86_block image
    simp only [top, VectorFrame.zeroAdd]
    refine ⟨Spend.xSlot read (by decide), tls, ?_⟩
    erw [saved, frame _ _ key, ite_eq_right (by simp)]
    x86_block image
    simp only [top]
    refine ⟨Spend.xSlot read (by decide), ?_⟩
    rw [stack] at link
    erw [frame _ _ (linkGap sp 24 (by decide))]
    simp (config := { decide := true }) (disch := decide) only
      [ShortReturn, GetOp.Restored, put_apply, ↓reduceIte, old, stack, and_true, frame]
    exact ⟨link, rfl, trivial, (BitVec.add_assoc ..).symm⟩
  x86_block image
  simp only [VectorFrame.zeroAdd, old 7 (by decide) (by decide)]
  refine ⟨size, ?_⟩
  rw [frame _ _ apart]
  rcases layout with ⟨raw, _⟩ | ⟨raw, _⟩
  · rw [raw, ite_eq_right (by interval_cases n <;> decide +kernel)]
    x86_block image
    rw [ite_eq_right (by interval_cases n <;> decide +kernel)]
    exact miss _
  · rw [raw, ite_eq_left (by interval_cases n <;> decide +kernel)]
    x86_block image
    rw [ite_eq_left (by interval_cases n <;> decide +kernel)]
    exact miss _

private def WitnessSaved (r : Nat → Word) (sp fs : Word) (heap : Memory) : Prop :=
  readLE heap (sp + 64#64) 8 = r 14 ∧ readLE heap (sp + 56#64) 8 = r 13 ∧
  readLE heap (sp + 48#64) 8 = r 12 ∧ readLE heap (sp + 40#64) 8 = r 5 ∧
  readLE heap (sp + 32#64) 8 = r 3 ∧ readLE heap (sp + 24#64) 8 = readLE heap (fs + 40) 8

private theorem witnessEntry (mapped : Mapped base coreAMD64IsWitnessProgram m)
    (safe : DisjointRead sp 72 base coreAMD64IsWitnessProgram.size)
    (write : UserSpan p.writable sp 72) (stack : r 4 = sp + 72)
    (tls : UserSpan p.readable (fs + 40) 8) (key : DisjointRead sp 72 (fs + 40) 8)
    (ex : UserSpan p.executable base coreAMD64IsWitnessProgram.size) :
    CheckedArrives p ⟨base, r, f, m, fs⟩ (fun t =>
      t.pc = base + 36 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 7 = r 7 ∧ t.regs 15 = r 15 ∧
      Framed m t.mem sp 72 ∧ WitnessSaved r sp fs t.mem) := by
  have initial : Framed m m sp 72 := fun _ _ _ => rfl
  rw [← BitVec.add_zero base]
  x86_block mapped
  iterate 5 x86_save mapped safe stack write
  rename_i after pushes
  x86_frame stack
  refine ⟨tls, Spend.xSlot write (by decide), ?_⟩
  apply VectorFrame.resume mapped safe
  · apply Framed.write
    · decide
    · exact pushes
  intro current filled
  refine ⟨(ex.2 36 (by decide +kernel)).1, _, .refl, rfl, rfl, VectorFrame.addZero _,
    rfl, rfl, filled, ?_⟩
  dsimp only
  unfold WitnessSaved
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, true_and]
  exact (pushes _ _ key).trans (filled _ _ key).symm

/-- The linked IsWitnessProgram returns false on zero through three
bytes. Only the private 72-byte frame can change. -/
theorem shortWitness (mapped : Mapped base coreAMD64IsWitnessProgram m)
    (safe : DisjointRead sp 72 base coreAMD64IsWitnessProgram.size)
    (read : UserSpan p.readable sp 80) (write : UserSpan p.writable sp 72)
    (stack : r 4 = sp + 72) (link : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (size : UserSpan p.readable (r 7 + 28) 4) (apart : DisjointRead sp 72 (r 7 + 28) 4)
    (layout : Core.Storage m (r 7) data n) (bound : n ≤ 3)
    (tls : UserSpan p.readable (fs + 40) 8) (key : DisjointRead sp 72 (fs + 40) 8)
    (ex : UserSpan p.executable base coreAMD64IsWitnessProgram.size) :
    Returns p ⟨base, r, f, m, fs⟩ (ShortReturn r m sp fs 72) := by
  obtain ⟨_, ⟨pc, rs, flags, heap, seg⟩, path, addr, thread, top, script, keep, frame, saved⟩ :=
    witnessEntry (f := f) mapped safe write stack tls key ex
  dsimp only at addr thread top script keep frame saved
  subst pc seg
  have image := frame.mapped safe mapped
  have exec : Need (some p) (fun p => UserSpan p.executable base coreAMD64IsWitnessProgram.size) :=
    Need.some.mpr ex
  apply Returns.prepend path
  change RunToRet (some p) _ _
  have miss {regs : Nat → Word} (flags : Flags) (bp : regs 4 = sp) (old : regs 15 = r 15) :
      RunToRet (some p) ⟨base + 104, regs, flags, heap, fs⟩ (ShortReturn r m sp fs 72) := by
    obtain ⟨s14, s13, s12, s5, s3, guard⟩ := saved
    x86_block image
    simp only [bp, VectorFrame.zeroAdd]
    refine ⟨Spend.xSlot read (by decide), tls, ?_⟩
    erw [guard, ite_eq_right (by simp)]
    x86_block image
    simp only [bp, BitVec.reduceAdd]
    iterate 6 refine ⟨Spend.xSlot read (by decide), ?_⟩
    rw [stack] at link
    erw [frame _ _ (linkGap sp 72 (by decide))]
    simp (config := { decide := true }) (disch := decide) only
      [ShortReturn, GetOp.Restored, put_apply, ↓reduceIte, old, stack, and_true, frame,
        s14, s13, s12, s5]
    exact ⟨link, rfl, trivial, (BitVec.add_assoc sp 72 8).symm, s3⟩
  x86_block image
  simp only [VectorFrame.zeroAdd, script]
  refine ⟨size, ?_⟩
  rw [frame _ _ apart]
  rcases layout with ⟨raw, _⟩ | ⟨raw, _⟩
  · rw [raw, ite_eq_right (by interval_cases n <;> decide +kernel)]
    x86_block image
    rw [ite_eq_left (by interval_cases n <;> decide +kernel)]
    exact miss _ top keep
  · rw [raw, ite_eq_left (by interval_cases n <;> decide +kernel)]
    x86_block image
    rw [ite_eq_right (by interval_cases n <;> decide +kernel)]
    exact miss _ top keep

end BtcLean.Impl.ISA.X86.Verify
