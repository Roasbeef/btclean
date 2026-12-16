import BtcLean.Impl.ISA.X86.EvalPubKeyLaxLengthWalk

/-!
  # One big-endian length update

  Both INTEGER decoders shift the running length by eight,
  add the current byte and test the advanced pointer.

  Checked claims:
  * A measured byte updates the correct accumulator without
    changing the saved caller registers.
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

/-- RDI or R9 holds the first address past the significant digits. -/
def lengthFence (first : Bool) : Nat := if first then 7 else 9

/-- Each loop loads the next significant byte at its own site. -/
def lengthFold (first : Bool) : Word := if first then 560 else 664

/-- The two loops end at jumps to the payload bounds checks. -/
def lengthDone (first : Bool) : Word := if first then 579 else 684

/-- The length decoder keeps the caller registers. When parsing the
second field it must also preserve the first field's cursor and length. -/
def LengthSaved (first : Bool) (r q : Nat → Word) : Prop :=
  q 3 = r 3 ∧ q 4 = r 4 ∧ q 5 = r 5 ∧ q 12 = r 12 ∧ q 13 = r 13 ∧
  q 14 = r 14 ∧ q 15 = r 15 ∧ (first = false → q 1 = r 1 ∧ q 2 = r 2)

/-- The same registers survive adjacent length scans. -/
theorem LengthSaved.trans {u v : Nat → Word}
    (one : LengthSaved first r u) (two : LengthSaved first u v) : LengthSaved first r v := by
  obtain ⟨a, b, c, d, e, f, g, h⟩ := one
  obtain ⟨j, k, l, m, n, o, p, q⟩ := two
  exact ⟨j.trans a, k.trans b, l.trans c, m.trans d, n.trans e, o.trans f, p.trans g,
    fun side => ⟨(q side).1.trans (h side).1, (q side).2.trans (h side).2⟩⟩

private theorem shift (n byte : Nat) :
    (word n <<< 8) + word byte = word (n * 256 + byte) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, word, word, word, BitVec.ofNat_add, BitVec.ofNat_mul]
  rfl

/-- The load, shift and addition include exactly one measured byte.
The incremented cursor selects the back edge or the final jump. -/
theorem lengthByte {ptr endPtr : Word} {n byte : Nat}
    (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 0 = ptr) (limit : r (lengthFence first) = endPtr)
    (acc : r (scanCount first) = word n) (read : UserSpan p.readable ptr 1)
    (value : readLE m ptr 1 = word byte) :
    CheckedArrives p ⟨base + lengthFold first, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if ptr + 1 = endPtr then lengthDone first else lengthFold first) ∧
      t.mem = m ∧ t.fsBase = fs ∧
      t.regs 0 = ptr + 1 ∧ t.regs (lengthFence first) = endPtr ∧
      t.regs (scanCount first) = word (n * 256 + byte) ∧
      t.regs (scanStart first) = r (scanStart first) ∧ LengthSaved first r t.regs) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  cases first <;>
    simp only [lengthFold, lengthDone, lengthFence, scanStart, scanCount,
      Bool.false_eq_true, ↓reduceIte] at * <;> x86_block code
  all_goals
    simp only [src, acc, limit, BitVec.reduceAdd, zeroAdd, addZero]
    refine ⟨read, ?_⟩
    rw [value]
    by_cases equal : ptr + 1 = endPtr
    · rw [ite_eq_left equal, ite_eq_right (by simpa using equal.symm)]
      exact ⟨(ex.2 _ (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, limit,
        shift n byte, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [put]⟩
    rw [ite_eq_right equal, ite_eq_left (by simpa using Ne.symm equal)]
    exact ⟨(ex.2 _ (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, limit,
      shift n byte, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [put]⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
