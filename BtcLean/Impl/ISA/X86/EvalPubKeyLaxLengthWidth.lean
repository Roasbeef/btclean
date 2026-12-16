import BtcLean.Impl.ISA.X86.EvalPubKeyLaxLengthBytes

/-!
  # The significant length bound

  The width comparison uses the count left by the measured zero
  scan. Both branches clear the return register before the test.

  Checked claims:
  * At most three significant length bytes reach accumulation.
    Every larger count returns through the failure epilogue.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (natOfBytes)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base fs data : Word} {first : Bool} {a b body : List UInt8}
  {off total z : Nat}

/-- The two width checks enter the corresponding accumulation setup. -/
def lengthSetup (first : Bool) : Word := if first then 545 else 649

/-- The actual unsigned comparison admits up to three significant
length bytes and sends all wider fields to the zero-result epilogue. -/
theorem lengthWidth {n : Nat} (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (count : r (scanCount first) = word n) (small : n ≤ 127) :
    CheckedArrives p ⟨base + lengthLimit first, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if n < 4 then lengthSetup first else 416) ∧
      t.mem = m ∧ t.fsBase = fs ∧ t.regs = put r 0 0) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  cases first <;>
    simp only [lengthLimit, lengthSetup, scanCount, Bool.false_eq_true, ↓reduceIte] at * <;>
    x86_block code
  all_goals
    simp only [count, BitVec.reduceAdd]
    by_cases few : n < 4
    · have hs : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rw [ite_eq_left few, ite_eq_right (by rcases hs with rfl | rfl | rfl | rfl <;> decide)]
      exact ⟨(ex.2 _ (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩
    have ge : ¬(word n).toNat < 3 := by simp [word]; omega
    have ne : word n ≠ 3 := by
      intro eq
      have := congrArg BitVec.toNat eq
      simp [word] at this
      omega
    rw [ite_eq_right few, ite_eq_left (by simpa using And.intro (Nat.le_of_not_lt ge) ne)]
    exact ⟨(ex.2 416 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

/-- The checked setup points RAX at the first byte, leaves the end
address as the loop fence and initializes the accumulator to zero. -/
theorem lengthInit {n : Nat} (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data)
    (start : r (scanStart first) = word off) (count : r (scanCount first) = word n) :
    CheckedArrives p ⟨base + lengthSetup first, r, f, m, fs⟩ (fun t =>
      t.pc = base + lengthFold first ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs 0 = data + word off ∧
      t.regs (lengthFence first) = data + word off + word n ∧
      t.regs (scanCount first) = word 0 ∧
      t.regs (scanStart first) = word (off + n) ∧ LengthSaved first r t.regs) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  cases first <;>
    simp only [lengthSetup, lengthFold, lengthFence, scanStart, scanCount,
      Bool.false_eq_true, ↓reduceIte] at *
  · x86_block code 664
    simp only [src, start, count, zeroAdd, addZero]
    exact ⟨(ex.2 664 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl,
      rfl, rfl, (BitVec.ofNat_add off n).symm,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  x86_block code 560
  simp only [src, start, count, zeroAdd, addZero]
  exact ⟨(ex.2 560 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl,
    rfl, rfl, (BitVec.ofNat_add off n).symm,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
