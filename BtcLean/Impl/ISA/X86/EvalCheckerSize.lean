import BtcLean.Impl.ISA.X86.EvalCheckerTag

/-!
  # Checking the measured key length

  The tag determines whether the implementation loads 33 or 65.
  Both blocks join at the same pointer subtraction. The measured
  range then determines whether the checker can attempt the copy.

  Checked claims:
  * Both constants reach +114 with the original endpoints.
  * The comparison reaches +122 on equal lengths and +91 otherwise.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Checker

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

/-- A recognized tag loads the expected size into both RCX and RDX,
with unchanged input endpoints and preserved method arguments. -/
theorem expectedSize (code : Mapped base coreAMD64CheckECDSASignature m)
    (ex : UserSpan p.executable base coreAMD64CheckECDSASignature.size)
    (tag : UInt8) (known : Spend.keySize tag ≠ 0) :
    CheckedArrives p ⟨base + word (keyRoute tag), r, f, m, fs⟩ (fun t =>
      t.pc = base + 114 ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 1 = word (Spend.keySize tag) ∧ t.regs 2 = t.regs 1 ∧
      ∀ j, j ∈ [0, 3, 4, 5, 6, 12, 13, 14] → t.regs j = r j) := by
  have alt : Spend.keySize tag = 33 ∨ Spend.keySize tag = 65 := by
    unfold Spend.keySize at known ⊢
    split_ifs at * <;> simp_all
  rcases alt with short | long
  · rw [keyRoute, short, ite_eq_left rfl]
    x86_block code
    refine ⟨(ex.2 114 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    simp (disch := omega) only [put_apply, ite_eq_right]
  rw [keyRoute, long, ite_eq_right (by decide), ite_eq_left rfl]
  x86_block code 114
  refine ⟨(ex.2 114 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

/-- The checker takes the rejecting edge precisely when the difference
between end and begin disagrees with the expected count. -/
theorem measure (code : Mapped base coreAMD64CheckECDSASignature m)
    (ex : UserSpan p.executable base coreAMD64CheckECDSASignature.size) :
    CheckedArrives p ⟨base + 114, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if r 1 = r 0 - r 6 then 122 else 91) ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 0 = r 0 - r 6 ∧ ∀ j, j ≠ 0 → t.regs j = r j) := by
  x86_block code
  by_cases hit : r 1 = r 0 - r 6
  · rw [ite_eq_left hit, ite_eq_right (by simpa using hit)]
    refine ⟨(ex.2 122 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, ?_⟩
    exact fun j hj => by simp only [put_apply, ite_eq_right hj]
  rw [ite_eq_right hit, ite_eq_left (by simpa using hit)]
  refine ⟨(ex.2 91 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, ?_⟩
  exact fun j hj => by simp only [put_apply, ite_eq_right hj]

end BtcLean.Impl.ISA.X86.Eval.Checker
