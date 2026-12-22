import BtcLean.Impl.ISA.RV64.VerifyCopyByte

/-!
  # Publishing the saved RV64 P2SH stack

  Checked claims:
  * For any saved byte count the verifier installs all three stack pointers,
    preserves reads outside the header and rejoins the common path.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory}
  {base sp guard buf : Word}

/-- The verifier sets both end pointers to the saved base plus
the spilled byte count and resumes at the locking script setup. -/
theorem installCopyBytes {dst bytes : Word} (mapped : Text.Mapped base verdictCode m)
    (safe : DisjointRead sp 104 base verdictCode.size)
    (read : Span p.readable sp 720) (write : Span p.writable sp 720)
    (aligned : sp.toNat % 8 = 0) (live : Live r sp guard regs)
    (length : readLE m sp 8 = bytes) (slot : readLE m (sp + 16) 8 = dst)
    (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p ⟨base + 956, regs, m⟩ (fun t =>
      t.pc = base + 254 ∧ Live r sp guard t.regs ∧
      t.regs 18 = regs 18 ∧ t.regs 26 = regs 26 ∧
      Output.Header t.mem (sp + 80) dst (dst + bytes) (dst + bytes) ∧
      Framed m t.mem (sp + 80) 24) := by
  have stack := live.1
  have fresh : Framed m m sp 104 := fun _ _ _ => rfl
  have first : DataAccess p.readable sp 8 :=
    ⟨aligned, by simpa using read.field 0 8 (by decide)⟩
  rv_block mapped
  rw [stack, length, slot]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), first, ?_⟩
  rv_spill mapped safe stack write aligned
  rw [BitVec.add_comm bytes]
  iterate 2 rv_spill mapped safe stack write aligned
  refine ⟨_, .refl, rfl, ?_, rfl, rfl, ?_, ?_⟩
  · simpa (config := { decide := true }) only [Live, put_apply, ↓reduceIte] using live
  · dsimp only [Output.Header]
    simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, DisjointRead.read_field,
      Scan.read_eight, true_and]
    exact ⟨Scan.read_eight .., Scan.read_eight ..⟩
  · dsimp only
    have first : sp + 80 = sp + 80 + (0#64) := (BitVec.add_zero _).symm
    have second : sp + 96 = sp + 80 + (16#64) := by rw [BitVec.add_assoc]; rfl
    have third : sp + 88 = sp + 80 + (8#64) := by rw [BitVec.add_assoc]; rfl
    rw [second, third]
    conv => arg 2; arg 2; arg 2; arg 3; rw [first]
    iterate 3 apply Framed.write (by decide)
    exact fun _ _ _ => rfl

/-- With one 24-byte element copied, the verifier publishes the
saved vector and resumes at the locking script setup. -/
theorem installCopy {dst : Word} (mapped : Text.Mapped base verdictCode m)
    (safe : DisjointRead sp 104 base verdictCode.size)
    (read : Span p.readable sp 720) (write : Span p.writable sp 720)
    (aligned : sp.toNat % 8 = 0) (live : Live r sp guard regs)
    (length : readLE m sp 8 = 24) (slot : readLE m (sp + 16) 8 = dst)
    (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p ⟨base + 956, regs, m⟩ (fun t =>
      t.pc = base + 254 ∧ Live r sp guard t.regs ∧
      t.regs 18 = regs 18 ∧ t.regs 26 = regs 26 ∧
      Output.Header t.mem (sp + 80) dst (dst + 24) (dst + 24) ∧
      Framed m t.mem (sp + 80) 24) :=
  installCopyBytes mapped safe read write aligned live length slot ex

end BtcLean.Impl.ISA.RV64.Verify
