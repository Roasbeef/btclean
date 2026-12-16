import BtcLean.Impl.ISA.X86.EvalLegacyOutputCount

/-!
  # Zero and nonzero output vectors

  A zero output count goes directly to the lock time. In the
  nonempty case the stored method clears the low byte of R14 and
  the loop starts with index and byte offset zero.

  Checked claims:
  * The reached R12D selects the empty case exactly when the count is zero.
  * The nonempty path reaches the output comparison at +2061.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs : Word} {s t : State}

/-- The low count word selects either the empty exit at +981 or
the nonempty setup. The preceding count bound prevents truncation. -/
theorem outputTest {n : Nat} (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (count : r 12 = word n) (small : n ≤ 2 ^ 17) :
    CheckedArrives p ⟨base + 1929, r, f, m, fs⟩ (fun t =>
      t.pc = (if n = 0 then base + 981 else base + 1938) ∧
      t.mem = m ∧ t.regs = r ∧ t.fsBase = fs) := by
  x86_block code
  have zero : ((((word n).truncate 32).zeroExtend 64) == 0) = true ↔ n = 0 := by
    rw [beq_iff_eq, ← BitVec.toNat_inj]
    simp only [word, BitVec.toNat_ofNat, BitVec.zeroExtend, BitVec.truncate,
      BitVec.toNat_setWidth, show (0 : Word).toNat = 0 from rfl]
    omega
  simp only [count, zero]
  split_ifs
  · exact ⟨(ex.2 981 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩
  exact ⟨(ex.2 1938 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

/-- Method one clears the SINGLE flag and initializes both the output
index in EBX and the byte displacement in RBP to zero. -/
theorem outputStart (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (mode : (readLE m (sp + 68) 4).truncate 32 = 1)
    (read : UserSpan p.readable (sp + 68) 4) :
    CheckedArrives p ⟨base + 1938, r, f, m, fs⟩ (fun t =>
      t.pc = base + 2061 ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
      t.regs 15 = r 15 ∧ t.regs 13 = r 13 ∧ t.regs 12 = r 12 ∧
      (t.regs 14).truncate 8 = 0 ∧ t.regs 3 = 0 ∧ t.regs 5 = 0) := by
  x86_block code
  simp (config := { decide := true }) only [top, zeroAdd, mode, ↓reduceIte]
  refine ⟨read, (ex.2 2061 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, top, rfl, rfl, rfl, ?_, rfl, rfl⟩
  simp [put, BitVec.truncate]

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
