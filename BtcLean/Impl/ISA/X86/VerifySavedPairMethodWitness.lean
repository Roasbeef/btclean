import BtcLean.Impl.ISA.X86.VerifyShapes

/-!
  # OP_DUP rules out a witness program

  The 25-byte locking script falls inside the allowed size window.
  The helper must load the external pointer and first opcode.

  Checked claims:
  * The linked version check rejects OP_DUP and restores the caller.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

variable {base sp fs data : Word} {r : Nat → Word} {m : Memory} {p : Permissions}
  {f : Flags}

private theorem linkGap (sp : Word) (n : Nat) (small : n ≤ 72) :
    DisjointRead sp n (sp + BitVec.ofNat 64 n) 8 := by
  intro i hi
  rw [BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel, BitVec.toNat_add,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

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
      t.regs 0 = r 7 ∧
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
    rfl, rfl, rfl, filled, ?_⟩
  dsimp only
  unfold WitnessSaved
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, true_and]
  exact (pushes _ _ key).trans (filled _ _ key).symm

/-- A 25-byte external script starting with OP_DUP fails the
version check without reading the second opcode. -/
theorem keyHashWitness (mapped : Mapped base coreAMD64IsWitnessProgram m)
    (safe : DisjointRead sp 72 base coreAMD64IsWitnessProgram.size)
    (read : UserSpan p.readable sp 80) (write : UserSpan p.writable sp 72)
    (stack : r 4 = sp + 72) (link : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (size : UserSpan p.readable (r 7 + 28) 4) (apart : DisjointRead sp 72 (r 7 + 28) 4)
    (raw : readLE m (r 7 + 28) 4 = word 54)
    (ptr : UserSpan p.readable (r 7) 8) (obj : DisjointRead sp 72 (r 7) 8)
    (indirect : readLE m (r 7) 8 = data) (bytes : UserSpan p.readable data 1)
    (gap : DisjointRead sp 72 data 1) (dup : readLE m data 1 = 118)
    (tls : UserSpan p.readable (fs + 40) 8) (key : DisjointRead sp 72 (fs + 40) 8)
    (ex : UserSpan p.executable base coreAMD64IsWitnessProgram.size) :
    Returns p ⟨base, r, f, m, fs⟩ (ShortReturn r m sp fs 72) := by
  obtain ⟨_, ⟨pc, rs, flags, heap, seg⟩, path, addr, thread, top, script, keep, arg,
      frame, saved⟩ :=
    witnessEntry (f := f) mapped safe write stack tls key ex
  dsimp only at addr thread top script keep arg frame saved
  subst pc seg
  have image := frame.mapped safe mapped
  have exec : Need (some p) (fun p => UserSpan p.executable base coreAMD64IsWitnessProgram.size) :=
    Need.some.mpr ex
  apply Returns.prepend path
  change RunToRet (some p) _ _
  x86_block image
  simp only [VectorFrame.zeroAdd, script]
  refine ⟨size, ?_⟩
  rw [frame _ _ apart, raw, ite_eq_left (by decide +kernel)]
  x86_block image
  x86_block image
  simp only [VectorFrame.zeroAdd, VectorFrame.addZero, script]
  refine ⟨ptr, ?_⟩
  rw [frame _ _ obj, indirect]
  refine ⟨bytes, ?_⟩
  rw [frame _ _ gap, dup, ite_eq_right (by decide +kernel)]
  x86_block image
  obtain ⟨s14, s13, s12, s5, s3, guard⟩ := saved
  x86_block image
  simp only [top, VectorFrame.zeroAdd]
  refine ⟨Spend.xSlot read (by decide), tls, ?_⟩
  erw [guard, ite_eq_right (by simp)]
  x86_block image
  simp only [top, BitVec.reduceAdd]
  iterate 6 refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [stack] at link
  erw [frame _ _ (linkGap sp 72 (by decide))]
  simp (config := { decide := true }) (disch := decide) only
    [ShortReturn, GetOp.Restored, put_apply, ↓reduceIte, keep, stack, and_true, frame,
      s14, s13, s12, s5]
  exact ⟨link, rfl, trivial, (BitVec.add_assoc sp 72 8).symm, s3⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
