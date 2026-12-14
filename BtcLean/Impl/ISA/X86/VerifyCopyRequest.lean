import BtcLean.Impl.ISA.X86.VerifyTemplates

/-!
  # The x86-64 allocation request for a nonempty P2SH stack copy

  The checked verifier follows its saved low flag bit after the
  unlocking interpreter returns. A vector header occupies 24 bytes.

  Checked claims:
  * For 1 through 1000 items the linked code requests exactly 24
    bytes per item from operator new, with a readable saved link.
  * The caller retains the source bounds and stack byte size.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead readLE_store32)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f : Flags}
  {base sp fs src : Word} {depth : Nat}

private theorem masked (v : BitVec 32) :
    (((v.zeroExtend 64 &&& 1).truncate 32).zeroExtend 64) = (v &&& 1).zeroExtend 64 := by
  unfold BitVec.truncate BitVec.zeroExtend
  rw [BitVec.setWidth_and, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  rfl

/-- With P2SH enabled the verifier saves the source end and size, then
requests space for a copy of the nonempty stack's vector headers. -/
theorem requestStackCopy (mapped : Mapped base verdictCode m)
    (safe : DisjointRead sp 1920 base verdictCode.size)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (top : r 4 = sp + 1856) (bp : r 5 = sp + 2624) (yes : r 0 = 1)
    (onFlag : (readLE m (sp + 1960#64) 4).truncate 32 &&& 1 = 1)
    (pos : 0 < depth) (limit : depth ≤ 1000)
    (first : readLE m (sp + 1984#64) 8 = src)
    (last : readLE m (sp + 1992#64) 8 = src + word (24 * depth))
    (target : (base + 0x2cf370).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base verdictCode.size) :
    CheckedArrives p ⟨base + 324, r, f, m, fs⟩ (fun t =>
      t.pc = base + 0x2cf370 ∧ t.fsBase = fs ∧ t.regs 4 = sp + 1864 ∧
      t.regs 5 = sp + 2624 ∧ t.regs 15 = r 15 ∧ t.regs 3 = src ∧
      t.regs 7 = word (24 * depth) ∧ readLE t.mem (t.regs 4) 8 = base + 1302 ∧
      UserSpan p.readable (t.regs 4) 8 ∧
      readLE t.mem (sp + 1904#64) 8 = src + word (24 * depth) ∧
      readLE t.mem (sp + 1912#64) 8 = word (24 * depth) ∧
      (readLE t.mem (sp + 1896#64) 4).truncate 32 = 1 ∧
      Framed m t.mem sp 1920) := by
  have initial : Framed m m sp 1920 := fun _ _ _ => rfl
  have size : (word (24 * depth)).toNat = 24 * depth := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have distance : src + word (24 * depth) - src = word (24 * depth) := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have ne : src + word (24 * depth) ≠ src := by
    intro eq
    rw [eq, BitVec.sub_self] at distance
    rw [← distance, BitVec.toNat_zero] at size
    omega
  x86_block mapped
  x86_frame top
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide), ?_⟩
  rw [yes, ite_eq_right (by decide)]
  x86_block mapped
  x86_frame bp
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [masked, onFlag]
  x86_save mapped safe top write
  rw [masked, onFlag, ite_eq_right (by decide)]
  rename_i now _
  x86_block now
  x86_frame bp
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide), ?_⟩
  simp (disch := decide) only [DisjointRead.read_field, first, last]
  x86_save mapped safe top write
  x86_frame bp
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc] at distance
  rw [distance]
  x86_save mapped safe top write
  rw [ite_eq_left (by simpa using ne)]
  rename_i next _
  x86_block next
  x86_frame bp
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [Scan.read_eight]
  rw [ite_eq_right (by
    rw [decide_eq_true_eq, size]
    change ¬9223372036854775800 < 24 * depth
    omega)]
  x86_block next
  x86_frame bp
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot write (by decide), ?_⟩
  rw [Scan.read_eight]
  refine ⟨target, _, .refl, rfl, rfl, rfl, bp, rfl, rfl, rfl, ?_, Spend.xSlot access (by decide),
    ?_, ?_, ?_, ?_⟩
  · exact Scan.read_eight ..
  · simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]
  · simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]
  · simp (disch := decide) only [DisjointRead.read_field, readLE_store32]
    rfl
  · exact Framed.write (by decide) (by assumption)

end BtcLean.Impl.ISA.X86.Verify
