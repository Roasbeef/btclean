import BtcLean.Impl.ISA.X86.EvalPubKeyLaxLengthWidth

/-!
  # The INTEGER payload bounds

  The first check advances to the start of the second INTEGER.
  The second check allows unused trailing bytes.

  Checked claims:
  * The checked unsigned guard accepts a complete payload and
    rejects a declared length greater than the remaining input.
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

/-- The final length comparison precedes the corresponding payload. -/
def lengthCheck (first : Bool) : Word := if first then 183 else 257

/-- The second tag check and the two field scans start at separate sites. -/
def lengthNext (first : Bool) : Word := if first then 204 else 271

/-- The INTEGER decoders share the caller registers and source pointer. -/
def LaxSaved (r q : Nat → Word) : Prop :=
  q 4 = r 4 ∧ q 5 = r 5 ∧ q 12 = r 12 ∧ q 13 = r 13 ∧ q 14 = r 14 ∧ q 15 = r 15

/-- The parse failure reports zero from the original unwritten stack. -/
def LaxFailure (base : Word) (r : Nat → Word) (t : State) : Prop :=
  t.pc = base + 416 ∧ t.regs 0 = 0 ∧ LaxSaved r t.regs

/-- The first bound supplies the next field's offset. The second
retains the measured position and count for both INTEGERs. -/
def ContentAt (first : Bool) (base : Word) (r : Nat → Word) (off n : Nat) (t : State) : Prop :=
  t.pc = base + lengthNext first ∧ LaxSaved r t.regs ∧
  t.regs (scanStart first) = word off ∧ t.regs (scanCount first) = word n ∧
  (first = true → t.regs 3 = r 3 ∧ t.regs 6 = word (off + n)) ∧
  (first = false → t.regs 1 = r 1 ∧ t.regs 2 = r 2)

/-- Comparing against the unconsumed input rejects a truncated
INTEGER. The success arm permits arbitrary trailing bytes. -/
theorem lengthBound {n : Nat} (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (len : r 3 = word total) (start : r (scanStart first) = word off)
    (count : r (scanCount first) = word n) (pos : off ≤ total)
    (bound : total ≤ 520) (small : n < 2 ^ 64) :
    CheckedArrives p ⟨base + lengthCheck first, r, f, m, fs⟩ (fun t =>
      t.mem = m ∧ t.fsBase = fs ∧
      if off + n ≤ total then ContentAt first base r off n t else LaxFailure base r t) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  have lt : (word (total - off)).toNat < (word n).toNat ↔ ¬off + n ≤ total := by
    simp [word]
    omega
  cases first <;>
    simp only [lengthCheck, scanStart, scanCount, Bool.false_eq_true, ↓reduceIte] at * <;>
    x86_block code
  all_goals
    simp only [len, start, count, Tokenizer.word_sub pos]
    by_cases fits : off + n ≤ total
    case neg =>
      rw [ite_eq_left (by simpa using lt.mpr fits)]
      simp only [ite_eq_right fits]
      exact ⟨(ex.2 416 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl⟩
    rw [ite_eq_right (by simpa using mt lt.mp (not_not.mpr fits))]
    simp only [ite_eq_left fits]
  · exact ⟨(ex.2 271 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, start, count, by simp, fun _ => ⟨rfl, rfl⟩⟩
  x86_block code 204
  simp only [start, count, zeroAdd, addZero]
  exact ⟨(ex.2 204 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, start, count,
    fun _ => ⟨rfl, by rw [BitVec.add_comm (word n) (word off)]; exact
      (BitVec.ofNat_add off n).symm⟩, by simp⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
