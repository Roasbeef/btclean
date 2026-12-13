import BtcLean.Impl.ISA.RV64.VerifyShapes

/-!
  # Core RV64 witness program entry

  Core saves the registers and guard before determining whether the
  script is inline. The external size includes a bias of 29.

  Checked claims:
  * The raw size selects the correct length test.
  * All saved words refer to the original caller and guard.
  * Writes to the first 24 bytes of the frame leave all spills intact.
-/

namespace BtcLean.Impl.ISA.RV64.Verify.Witness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp guard data stop : Word} {r regs : Nat → Word} {m heap : Memory}
  {p : Permissions} {bytes : List UInt8}

/-- The guard and spilled registers at the common return address. -/
def Spills (r : Nat → Word) (m : Memory) (sp canary : Word) : Prop :=
  readLE m (sp + 24) 8 = canary ∧
    readLE m (sp + 88) 8 = r 1 ∧ readLE m (sp + 80) 8 = r 8 ∧
    readLE m (sp + 72) 8 = r 9 ∧ readLE m (sp + 64) 8 = r 18 ∧
    readLE m (sp + 56) 8 = r 19 ∧ readLE m (sp + 48) 8 = r 20 ∧
    readLE m (sp + 40) 8 = r 21

/-- Changes outside the spill words preserve the saved guard,
return link and six saved registers. -/
theorem Spills.after {canary : Word} (saved : Spills r m sp canary)
    (keep : ∀ i : Nat, 24 ≤ i → i + 8 ≤ 96 →
      readLE heap (sp + word i) 8 = readLE m (sp + word i) 8) :
    Spills r heap sp canary := by
  obtain ⟨key, ret, s0, s1, s2, s3, s4, s5⟩ := saved
  exact ⟨(keep 24 (by decide) (by decide)).trans key, (keep 88 (by decide) (by decide)).trans ret,
    (keep 80 (by decide) (by decide)).trans s0, (keep 72 (by decide) (by decide)).trans s1,
    (keep 64 (by decide) (by decide)).trans s2, (keep 56 (by decide) (by decide)).trans s3,
    (keep 48 (by decide) (by decide)).trans s4, (keep 40 (by decide) (by decide)).trans s5⟩

/-- The linked helper spills the guard, six saved registers and its return link. -/
def Saved (r : Nat → Word) (m heap : Memory) (sp guard : Word) : Prop :=
  Framed m heap sp 96 ∧ Spills r heap sp (readLE m guard 8)

/-- The stack pointer and guard locate the return frame. Registers
gp, tp and s6 through s11 keep their entry values. -/
def Live (r regs : Nat → Word) (sp guard : Word) : Prop :=
  regs 2 = sp ∧ regs 8 = guard ∧ regs 3 = r 3 ∧ regs 4 = r 4 ∧
    regs 22 = r 22 ∧ regs 23 = r 23 ∧ regs 24 = r 24 ∧ regs 25 = r 25 ∧
    regs 26 = r 26 ∧ regs 27 = r 27

/-- The linked branch dispatches to the inline or external length
test, preserving the original arguments and the signed raw size. -/
theorem enter (mapped : Text.Mapped base coreRV64IsWitnessProgram m)
    (safe : DisjointRead sp 96 base coreRV64IsWitnessProgram.size)
    (write : Span p.writable sp 96)
    (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp + 96)
    (cell : DataAccess p.readable (base + 0x6b1054#64) 8)
    (cellGap : DisjointRead sp 96 (base + 0x6b1054#64) 8)
    (sizeGap : DisjointRead sp 96 (r 10 + 28) 4)
    (ptr : readLE m (base + 0x6b1054#64) 8 = guard)
    (valid : DataAccess p.readable guard 8) (apart : DisjointRead sp 96 guard 8)
    (length : DataAccess p.readable (r 10 + 28) 4)
    (ex : TextAccess p base coreRV64IsWitnessProgram.size) :
    let raw := ((readLE m (r 10 + 28) 4).truncate 32).signExtend 64
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      t.pc = (if (28 : Word).toNat < raw.toNat then base + 90 else base + 42) ∧
      t.regs 14 = raw ∧ t.regs 10 = r 10 ∧ t.regs 15 = r 10 ∧
      t.regs 11 = r 11 ∧ t.regs 9 = r 12 ∧ Live r t.regs sp guard ∧
      Saved r m t.mem sp guard) := by
  intro raw
  have initial : Framed m m sp 96 := fun _ _ _ => rfl
  rw [← BitVec.add_zero base]
  rv_block mapped
  rv_spill mapped safe stack write aligned
  rename_i first firstFrame
  refine ⟨length, cell, ?_⟩
  simp only [BitVec.reduceAdd, firstFrame _ _ cellGap, firstFrame _ _ sizeGap, ptr]
  refine ⟨valid, ?_⟩
  rw [firstFrame _ _ apart]
  iterate 7 rv_spill mapped safe stack write aligned
  rename_i now frame
  simp only [decide_eq_true_eq, BitVec.add_zero, BitVec.reduceAdd]
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, frame, ?_⟩
  · simp (config := { decide := true }) only [Live, put_apply, ↓reduceIte, and_self]
  · simp (disch := decide) only [Spills, DisjointRead.read_field]
    exact ⟨Scan.read_eight .., Scan.read_eight .., Scan.read_eight .., Scan.read_eight ..,
      Scan.read_eight .., Scan.read_eight .., Scan.read_eight .., Scan.read_eight ..⟩

end BtcLean.Impl.ISA.RV64.Verify.Witness
