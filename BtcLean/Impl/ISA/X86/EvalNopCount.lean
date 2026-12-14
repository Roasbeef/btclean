import BtcLean.Impl.ISA.X86.EvalCopyReturn

/-!
  # The OP_NOP operation count in the linked x86-64 interpreter

  The base-script route checks the size of the published data and
  increments the counter for each opcode above OP_16.

  Checked claims:
  * The successful read of OP_NOP with an empty data vector charges
    one operation and permits dispatch when fewer than 201 operations
    have already been charged.
-/

namespace BtcLean.Impl.ISA.X86.Eval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead readLE_store32)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.VectorFrame (zeroAdd)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap : Memory}
  {base fs sp err ret stack fresh : Word} {n : Nat}

/-- A counted operation updates the four-byte counter in the
interpreter frame. -/
def charge (m : Memory) (sp : Word) :=
  storeLE 4 m (sp + 100#64) (readLE m (sp + 100#64) 4 + 1)

private theorem readCharge (m : Memory) (sp : Word)
    (count : (readLE m (sp + 100#64) 4).truncate 32 = BitVec.ofNat 32 n) :
    (readLE (charge m sp) (sp + 100#64) 4).truncate 32 = BitVec.ofNat 32 (n + 1) := by
  rw [charge, readLE_store32, BitVec.truncate, BitVec.setWidth_add _ _ (by decide),
    ← BitVec.truncate, count, BitVec.ofNat_add]
  rfl

set_option maxHeartbeats 1400000 in
-- Follow the linked size, version, count and branch checks.
/-- OP_NOP with fewer than 201 preceding counted operations reaches
the table lookup, preserving the frame and script registers. -/
theorem countNop (mapped : Mapped base body m) (bp : r 5 = sp + 1840)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (success : r 0 = 1)
    (version : (readLE m (sp + 168#64) 4).truncate 32 = 0)
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1)
    (size : (readLE m (sp + 296#64) 8 - readLE m (sp + 288#64) 8).toNat ≤ 520)
    (op : readLE m (sp + 180#64) 4 = 97)
    (count : (readLE m (sp + 100#64) 4).truncate 32 = BitVec.ofNat 32 n)
    (bound : n < 201) (ex : UserSpan p.executable base body.size) :
    CheckedArrives p ⟨base + 533, r, f, m, fs⟩ (fun t =>
      t.pc = base + 1094 ∧ t.regs 6 = 97 ∧ t.fsBase = fs ∧ t.mem = charge m sp ∧
      (readLE t.mem (sp + 100#64) 4).truncate 32 = BitVec.ofNat 32 (n + 1) ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12) := by
  x86_block mapped
  rw [success, ite_eq_right (by decide)]
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide), ?_⟩
  rw [Barrier.above, ite_eq_right (by simpa using size)]
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide), ?_⟩
  rw [version, op, ite_eq_left (by decide)]
  x86_block mapped
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have store : UserSpan p.writable (sp + 100#64) 4 := Spend.xSlot write (by decide)
  refine ⟨⟨Spend.xSlot access (by decide), store⟩, ?_⟩
  have charged := readCharge m sp count
  have cur := mapStore (v := readLE m (sp + 100#64) 4 + 1) mapped ex store
  x86_block cur
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  unfold charge at charged
  rw [charged, ite_eq_left (by
    simp [← BitVec.toNat_inj]
    omega)]
  x86_block cur
  x86_block cur
  x86_block cur
  simp (disch := decide) only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, DisjointRead.read_field, active]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  x86_block cur
  x86_block cur
  exact ⟨(ex.2 1094 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, charged, rfl, bp, rfl⟩

end BtcLean.Impl.ISA.X86.Eval
