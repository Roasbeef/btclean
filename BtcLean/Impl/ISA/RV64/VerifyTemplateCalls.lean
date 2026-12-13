import BtcLean.Impl.ISA.RV64.VerifyTemplateFrame
import BtcLean.Impl.ISA.RV64.VerifyNonmatchingCalls

/-!
  # Following the two template calls and their returns

  The linked helpers return false from the size or bytes of the
  locking script. The verifier then either accepts or reads the witness vector
  according to the saved witness flag.

  Checked claims:
  * The P2SH call restores its caller at the linked continuation.
  * The witness call preserves the P2SH flag and its false return
    reaches the same P2SH call as the witness-disabled path.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r regs : Nat → Word}
  {base sp low guard witness : Word} {enabled empty : Bool}

/-- The P2SH call and its complete callee execution preserve a zero
witness match word and return false to the linked continuation. -/
theorem callP2SH (env : TemplateEnv p m base sp low guard witness r enabled empty)
    (args : TemplateArgs r sp guard witness enabled regs)
    (zero : readLE m (sp + 16) 8 = 0) :
    CheckedArrives p ⟨base + 878, regs, m⟩ (fun t =>
      t.pc = base + 888 ∧ t.regs 10 = 0 ∧
      TemplateArgs r sp guard witness enabled t.regs ∧ Framed m t.mem low 120 ∧
      readLE t.mem (sp + 16) 8 = 0) := by
  obtain ⟨⟨addr, rs, heap⟩, path, dest, link, script, saved, writes, bit⟩ :=
    invokeP2SH env.code.1 env.safe env.frame.2 env.align args zero env.code.2.1
  dsimp only at dest link script saved writes bit
  subst addr
  have first := localFrame env.top writes
  have next := env.after first
  have stack : rs 2 = low + 64 + 32 := by
    rw [saved.1.1.1, env.top, BitVec.add_assoc]
    rfl
  have align : (low + 64 : Word).toNat % 8 = 0 := by
    have := env.aligned
    rw [BitVec.toNat_add]
    change (low.toNat + 64) % 2 ^ 64 % 8 = 0
    omega
  have linkOk : rs 1 &&& ~~~1 = rs 1 := by
    rw [link]
    exact Guard.aligned_add env.code.2.1.1 (by decide)
  have cell : base + 0x5504 + 0x6b1602 = base + 0x6b6b06 := by
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨before, after, run, _, step, back, restored, no, changes⟩ :=
    Nonmatching.p2sh (keep := Slots low sp (fun _ _ => True)) next.p2sh.1
      (next.p2sh.2.2.storeField 64 32 (by decide))
      (next.localStack.1.field 64 32 (by decide)) (next.localStack.2.field 64 32 (by decide))
      align stack linkOk (cell.symm ▸ next.cell.1) (guard := guard)
      (cell.symm ▸ next.cell.2.2) next.key.1 (next.key.2.storeField 64 32 (by decide))
      (by rw [script]; exact next.length.1) (by rw [script]; exact next.length.2.2)
      (fun _ _ h => h.1.storeField 64 32 (by decide)) next.p2sh.2.1
  exact ⟨after, path.trans (run.trans (.single step)), back.trans link, no, saved.restored restored,
    joinFrames first (helperFrame (off := 64) (by decide) changes),
    (changes _ _ ((callerSlot env.top (off := 16) (n := 8) (by decide)).storeField
      64 32 (by decide))).trans bit⟩

/-- With witness enforcement enabled, the witness program predicate
returns false and the caller resumes with the P2SH flag set. -/
theorem callWitness (env : TemplateEnv p m base sp low guard witness r true empty)
    (args : TemplateArgs r sp guard witness true regs)
    (p2sh : readLE m (sp + 8) 8 = 1) :
    CheckedArrives p ⟨base + 1048, regs, m⟩ (fun t =>
      t.pc = base + 1062 ∧ t.regs 10 = 0 ∧
      TemplateArgs r sp guard witness true t.regs ∧ Framed m t.mem low 120 ∧
      readLE t.mem (sp + 8) 8 = 1) := by
  obtain ⟨⟨addr, rs, heap⟩, path, dest, link, script, _, _, saved, writes, bit⟩ :=
    invokeWitness env.code.1 env.safe env.frame.2 env.align args env.code.2.1
  dsimp only at dest link script saved writes bit
  subst addr
  have first := localFrame env.top writes
  have next := env.after first
  have align : low.toNat % 8 = 0 := by have := env.aligned; omega
  have linkOk : rs 1 &&& ~~~1 = rs 1 := by
    rw [link]
    exact Guard.aligned_add env.code.2.1.1 (by decide)
  have cell : base + 0x5ab2 + 0x6b1054 = base + 0x6b6b06 := by
    rw [BitVec.add_assoc]
    rfl
  have smaller : ∀ {a : Word} {n : Nat}, DisjointRead low 120 a n →
      DisjointRead low 96 a n := fun h i hi => le_trans (by decide) (h i hi)
  obtain ⟨before, after, run, _, step, back, restored, no, changes⟩ :=
    Nonmatching.witness (keep := Slots low sp (fun _ _ => True)) next.program.1
      (smaller next.program.2.2)
      next.localStack.1 next.localStack.2 align (saved.1.1.1.trans env.top) linkOk
      (cell.symm ▸ next.cell.1) (cell.symm ▸ smaller next.cell.2.1)
      (by rw [script]; exact smaller next.length.2.1) (guard := guard)
      (cell.symm ▸ next.cell.2.2) next.key.1 (smaller next.key.2)
      (by rw [script]; exact next.length.1) (by rw [script]; exact next.length.2.2)
      (fun _ _ h => smaller h.1) next.program.2.1
  exact ⟨after, path.trans (run.trans (.single step)), back.trans link, no, saved.restored restored,
    joinFrames first (fun a j safe => changes a j (smaller safe)),
    (changes _ _ (callerSlot env.top (off := 8) (n := 8) (by decide))).trans (bit.trans p2sh)⟩

end BtcLean.Impl.ISA.RV64.Verify
