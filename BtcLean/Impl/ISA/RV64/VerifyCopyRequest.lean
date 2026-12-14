import BtcLean.Impl.ISA.RV64.VerifyVerdict

/-!
  # The RV64 allocation request for a nonempty P2SH stack copy

  With P2SH active the verifier saves the entire main stack before
  calling EvalScript again. Each element has a 24-byte vector header.

  Checked claims:
  * For 1 through 1000 items the linked code requests exactly 24
    bytes per item at the operator new entry.
  * Both vector headers, the selected witness, source bounds and
    verifier arguments survive the two spills.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory}
  {base sp guard src : Word} {depth : Nat}

private theorem storeFirst (m : Memory) (sp v : Word) :
    store64 m sp v = storeLE 8 m (sp + 0#64) v := by rw [BitVec.add_zero]

/-- With P2SH enabled, a nonempty stack of at most 1000 elements
reaches the linked allocator with the byte size of the new vector.
The source cursors and both stack headers remain available. -/
theorem requestStackCopy (mapped : Text.Mapped base verdictCode m)
    (safe : DisjointRead sp 16 base verdictCode.size)
    (access : Span p.readable sp 720) (write : Span p.writable sp 720)
    (aligned : sp.toNat % 8 = 0)
    (live : Live r sp guard regs) (onFlag : r 13 &&& 1 = 1)
    (ptr : regs 26 = sp + 56) (yes : regs 10 = 1)
    (pos : 0 < depth) (limit : depth ≤ 1000)
    (first : readLE m (sp + 56) 8 = src)
    (last : readLE m (sp + 64) 8 = src + word (24 * depth))
    (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p ⟨base + 224, regs, m⟩ (fun t =>
      t.pc = base + 0x20a77c ∧ t.regs 1 = base + 748 ∧ t.regs 10 = word (24 * depth) ∧
      Live r sp guard t.regs ∧ t.regs 26 = sp + 56 ∧ t.regs 18 = regs 18 ∧
      t.regs 22 = src ∧ t.regs 27 = src + word (24 * depth) ∧
      readLE t.mem (sp + 8) 8 = 1 ∧ readLE t.mem sp 8 = word (24 * depth) ∧
      Framed m t.mem sp 16) := by
  have stack := live.1
  have fresh : Framed m m sp 16 := fun _ _ _ => rfl
  rv_block mapped
  rw [yes, ite_eq_right (by decide)]
  rv_block mapped
  rv_spill mapped safe stack write aligned
  rename_i after saved
  rw [live.2.2.2.2.1, onFlag] at saved after
  rw [live.2.2.2.2.1, onFlag, ite_eq_right (by decide)]
  rv_block after
  rw [stack]
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide),
    Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  simp (disch := decide) only [DisjointRead.read_field, first, last]
  have distance : src + word (24 * depth) - src = word (24 * depth) := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [distance]
  have top : DataAccess p.writable sp 8 := by
    simpa using Spend.rvSlot (off := 0#64) (n := 8) write aligned
      (by decide) (by decide) (by decide)
  refine ⟨top, ?_⟩
  rw [storeFirst]
  apply resumeSpill mapped safe
  · exact Framed.write (by decide) saved
  intro current framed
  rv_block current
  have size : (word (24 * depth)).toNat = 24 * depth := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ne : src + word (24 * depth) ≠ src := by
    intro eq
    rw [eq, BitVec.sub_self] at distance
    rw [← distance, BitVec.toNat_zero] at size
    omega
  rw [ite_eq_left (bne_iff_ne.mpr ne)]
  rv_block current
  rw [ite_eq_right (by
    rw [decide_eq_true_eq, size]
    change ¬ 9223372036854775800 < 24 * depth
    omega)]
  rv_block current
  rw [Guard.aligned_add ex.1 (by decide), distance]
  refine ⟨_, .refl, rfl, rfl, rfl, ?_, ptr, rfl, rfl, rfl, ?_, ?_, framed⟩
  · simpa (config := { decide := true }) only [Live, put_apply, ↓reduceIte] using live
  · dsimp only
    rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide), Scan.read_eight]
  · dsimp only
    rw [BitVec.add_zero, Scan.read_eight]

end BtcLean.Impl.ISA.RV64.Verify
