import BtcLean.Impl.ISA.RV64.VerifyWitness
import BtcLean.Impl.ISA.RV64.VerifyShapes

/-!
  # Dispatching the linked RV64 script template checks

  A true top item reaches the native witness test. The witness bit
  decides whether to call IsWitnessProgram. The saved P2SH bit
  determines whether to invoke IsPayToScriptHash next.

  Checked claims:
  * Clearing the local program preserves the stack and the flag word.
  * Each reached helper receives the locking script at its linked entry.
  * After a negative witness test the P2SH call sees a false match bit.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory}
  {base sp guard witness : Word} {enabled : Bool}

/-- The status arguments, flags, witness and locking script survive
the calls. Register s9 records the masked witness bit. -/
def TemplateArgs (r : Nat → Word) (sp guard witness : Word) (enabled : Bool)
    (regs : Nat → Word) : Prop :=
  Reporting r sp guard regs ∧ regs 9 = r 13 ∧ regs 18 = witness ∧ regs 23 = r 11 ∧
    regs 25 = (if enabled then 2048 else 0)

/-- The callee's ABI restoration recovers all template arguments. -/
theorem TemplateArgs.restored {out : Nat → Word}
    (args : TemplateArgs r sp guard witness enabled regs)
    (restored : GetOp.Restored regs out) : TemplateArgs r sp guard witness enabled out := by
  obtain ⟨_, top, gp, tp, s0, s1, s2, _, _, s5, _, s7, s8, s9, _, _⟩ := restored
  simpa only [TemplateArgs, Reporting, Leaving, top, gp, tp, s0, s1, s2, s5, s7, s8, s9]
    using args

/-- The three stores initialize the temporary witness program. Only
the witness mask determines the next branch. -/
theorem clearProgram (mapped : Text.Mapped base verdictCode m)
    (safe : DisjointRead sp 128 base verdictCode.size)
    (write : Span p.writable sp 720) (aligned : sp.toNat % 8 = 0)
    (args : Live r sp guard regs) (yes : regs 21 = 1) (ptr : regs 18 = witness)
    (flag : r 13 &&& 2048 = if enabled then 2048 else 0)
    (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p ⟨base + 646, regs, m⟩ (fun t =>
      t.pc = (if enabled then base + 1048 else base + 666) ∧
      TemplateArgs r sp guard witness enabled t.regs ∧ Framed m t.mem sp 128 ∧
      Keeps sp 8 104 m t.mem ∧ readLE t.mem (sp + 104) 8 = 0) := by
  obtain ⟨stack, gp, tp, err, flags, _, _, pk, key⟩ := args
  have fresh : Framed m m sp 128 := fun _ _ _ => rfl
  rv_block mapped
  iterate 3 rv_spill mapped safe stack write aligned
  rename_i now frame
  refine ⟨_, .refl, ?_, ?_, frame, ?_, ?_⟩
  · simp only [flags]
    cases enabled <;> erw [flag] <;> rfl
  · refine ⟨⟨⟨stack, gp, tp, key, yes⟩, err⟩, flags, ptr, pk, ?_⟩
    rw [← flags] at flag
    exact flag
  · intro off lo hi
    dsimp only
    have safeRead (dst : Word) (lo' : 104 ≤ dst.toNat) (hi' : dst.toNat ≤ 120) :
        ∀ i : Fin 8, 8 ≤ (off + BitVec.ofNat 64 i.val - dst).toNat := by
      intro i
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      have bound := i.isLt
      omega
    simp (disch := (apply safeRead <;> decide)) only [DisjointRead.read_field]
  · dsimp only
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]

/-- The saved P2SH bit controls the template call when witness
verification is disabled. -/
theorem selectP2SH {p2sh : Bool} (mapped : Text.Mapped base verdictCode m)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (args : TemplateArgs r sp guard witness false regs)
    (bit : readLE m (sp + 8) 8 = if p2sh then 1 else 0)
    (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p ⟨base + 666, regs, m⟩ (fun t =>
      t.pc = (if p2sh then base + 876 else base + 670) ∧
      t.mem = m ∧ TemplateArgs r sp guard witness false t.regs) := by
  rv_block mapped
  rw [args.1.1.1, bit]
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), _, .refl, ?_, rfl, ?_⟩
  · cases p2sh <;> rfl
  · exact args

private theorem saveProgram {off : Word} (mapped : Text.Mapped base verdictCode m)
    (safe : DisjointRead sp 24 base verdictCode.size)
    (lo : 8 ≤ off.toNat) (hi : off.toNat ≤ 16) :
    let out := store64 m sp (sp + 104)
    Text.Mapped base verdictCode out ∧ Framed m out sp 24 ∧
      readLE out (sp + off) 8 = readLE m (sp + off) 8 := by
  have gap : DisjointRead sp 8 base verdictCode.size := by
    simpa using safe.storeField 0 8 (by decide)
  refine ⟨mapped.afterStore 8 _ gap, ?_, ?_⟩
  · exact fun _ _ away => (by simpa using away.storeField 0 8 (by decide) :
      DisjointRead sp 8 _ _).read_store _ _
  · exact DisjointRead.read_store (by
      intro i bound
      rw [BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel, BitVec.toNat_add,
        BitVec.toNat_ofNat]
      omega) _ _

private theorem baseSlot {allow : Word → Prop} (write : Span allow sp 720)
    (aligned : sp.toNat % 8 = 0) : DataAccess allow sp 8 :=
  ⟨aligned, by simpa using write.field 0 8 (by decide)⟩

/-- The linked witness call passes the script and the two output
addresses. Only the first local slot is written before the call. -/
theorem invokeWitness (mapped : Text.Mapped base verdictCode m)
    (safe : DisjointRead sp 24 base verdictCode.size)
    (write : Span p.writable sp 720) (aligned : sp.toNat % 8 = 0)
    (args : TemplateArgs r sp guard witness true regs) (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p ⟨base + 1048, regs, m⟩ (fun t =>
      t.pc = base + 0x5ab2 ∧ t.regs 1 = base + 1062 ∧ t.regs 10 = r 11 ∧
      t.regs 11 = sp + 52 ∧ t.regs 12 = sp + 104 ∧ TemplateArgs r sp guard witness true t.regs ∧
      Framed m t.mem sp 24 ∧ readLE t.mem (sp + 8) 8 = readLE m (sp + 8) 8) := by
  rv_block mapped
  rw [args.1.1.1]
  refine ⟨baseSlot write aligned, ?_⟩
  obtain ⟨now, frame, bit⟩ := saveProgram (off := 8) mapped safe (by decide) (by decide)
  rv_block now
  refine ⟨_, .refl, rfl, rfl, args.2.2.2.1, rfl, rfl, ?_, frame, bit⟩
  exact args

/-- On a negative witness program test the verifier records zero in
the match slot and proceeds to the required P2SH check. -/
theorem missedWitness (mapped : Text.Mapped base verdictCode m)
    (safe : DisjointRead sp 24 base verdictCode.size)
    (access : Span p.readable sp 720) (write : Span p.writable sp 720)
    (aligned : sp.toNat % 8 = 0)
    (args : TemplateArgs r sp guard witness true regs)
    (no : regs 10 = 0) (p2sh : readLE m (sp + 8) 8 = 1)
    (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p ⟨base + 1062, regs, m⟩ (fun t =>
      t.pc = base + 878 ∧ TemplateArgs r sp guard witness true t.regs ∧
      Framed m t.mem sp 24 ∧ readLE t.mem (sp + 16) 8 = 0) := by
  have stack := args.1.1.1
  have fresh : Framed m m sp 24 := fun _ _ _ => rfl
  rv_block mapped
  rv_spill mapped safe stack write aligned
  rename_i now frame
  rw [no, ite_eq_left (by decide)]
  rw [no] at now frame
  rv_block now
  rw [stack, DisjointRead.read_field _ _ _ _ _ _ _ (by decide), p2sh, ite_eq_left (by decide)]
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide),
    _, .refl, rfl, ?_, ?_, ?_⟩
  · exact args
  · exact frame
  · dsimp only
    rw [Scan.read_eight]

/-- When only P2SH is enabled the witness match slot starts at zero. -/
theorem noWitness (mapped : Text.Mapped base verdictCode m)
    (write : Span p.writable sp 720) (aligned : sp.toNat % 8 = 0)
    (args : TemplateArgs r sp guard witness false regs) (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p ⟨base + 876, regs, m⟩ (fun t =>
      t.pc = base + 878 ∧ TemplateArgs r sp guard witness false t.regs ∧
      Framed m t.mem sp 24 ∧ readLE t.mem (sp + 16) 8 = 0) := by
  rv_block mapped
  rw [args.1.1.1]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide),
    _, .refl, rfl, args, Framed.write (by decide) (fun _ _ _ => rfl), ?_⟩
  dsimp only
  rw [Scan.read_eight]

/-- Both routes to IsPayToScriptHash pass the locking script, preserve
the false witness match bit and call the same linked target. -/
theorem invokeP2SH (mapped : Text.Mapped base verdictCode m)
    (safe : DisjointRead sp 24 base verdictCode.size)
    (write : Span p.writable sp 720) (aligned : sp.toNat % 8 = 0)
    (args : TemplateArgs r sp guard witness enabled regs) (zero : readLE m (sp + 16) 8 = 0)
    (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p ⟨base + 878, regs, m⟩ (fun t =>
      t.pc = base + 0x5504 ∧ t.regs 1 = base + 888 ∧ t.regs 10 = r 11 ∧
      TemplateArgs r sp guard witness enabled t.regs ∧
      Framed m t.mem sp 24 ∧ readLE t.mem (sp + 16) 8 = 0) := by
  rv_block mapped
  rw [args.1.1.1]
  refine ⟨baseSlot write aligned, ?_⟩
  obtain ⟨now, frame, bit⟩ := saveProgram (off := 16) mapped safe (by decide) (by decide)
  rv_block now
  refine ⟨_, .refl, rfl, rfl, args.2.2.2.1, ?_, frame, bit.trans zero⟩
  exact args

end BtcLean.Impl.ISA.RV64.Verify
