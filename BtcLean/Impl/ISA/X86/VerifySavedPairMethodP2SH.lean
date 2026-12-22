import BtcLean.Impl.ISA.X86.VerifyShapes

/-!
  # The P2SH length check on a P2PKH output

  The selected external prevector records 25 plus 29 bytes in the
  size field. The linked P2SH check requires 23 plus 29.

  Checked claims:
  * The helper returns zero and restores the caller after the size test.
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

/-- The actual 54 in the external size field excludes P2SH
without dereferencing the script data pointer. -/
theorem keyHashP2SH (mapped : Mapped base coreAMD64IsPayToScriptHash m)
    (safe : DisjointRead sp 24 base coreAMD64IsPayToScriptHash.size)
    (read : UserSpan p.readable sp 32) (write : UserSpan p.writable sp 24)
    (stack : r 4 = sp + 24) (link : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (size : UserSpan p.readable (r 7 + 28) 4) (apart : DisjointRead sp 24 (r 7 + 28) 4)
    (raw : readLE m (r 7 + 28) 4 = word 54)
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
  have miss {regs : Nat → Word} (flags : Flags) (bp : regs 4 = sp)
      (keep : ∀ j, j ≠ 0 → j ≠ 4 → j ≠ 7 → regs j = r j) :
      RunToRet (some p) ⟨base + 35, regs, flags, heap, fs⟩ (ShortReturn r m sp fs 24) := by
    x86_block image
    simp only [bp, VectorFrame.zeroAdd]
    refine ⟨Spend.xSlot read (by decide), tls, ?_⟩
    erw [saved, frame _ _ key, ite_eq_right (by simp)]
    x86_block image
    simp only [bp]
    refine ⟨Spend.xSlot read (by decide), ?_⟩
    rw [stack] at link
    erw [frame _ _ (linkGap sp 24 (by decide))]
    simp (config := { decide := true }) (disch := decide) only
      [ShortReturn, GetOp.Restored, put_apply, ↓reduceIte, keep, stack, and_true, frame]
    exact ⟨link, rfl, trivial, (BitVec.add_assoc ..).symm⟩
  x86_block image
  simp only [VectorFrame.zeroAdd, old 7 (by decide) (by decide)]
  refine ⟨size, ?_⟩
  rw [frame _ _ apart]
  rw [raw, ite_eq_left (by decide +kernel)]
  x86_block image
  exact miss _ (by simp [put_apply, top]) (by
    intro j h0 h4 _
    simp [put_apply, h0, old j h0 h4])

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
