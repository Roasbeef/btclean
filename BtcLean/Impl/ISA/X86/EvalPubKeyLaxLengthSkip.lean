import BtcLean.Impl.ISA.X86.EvalPubKeyStrictScan

/-!
  # Scanning zeros in a long INTEGER length

  The two long-form branches count length bytes in the same
  registers as the corresponding content scans.

  Checked claims:
  * The checked comparison consumes one leading zero and branches
    according to the new count.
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

/-- The first and second long-form lengths use distinct byte tests. -/
def lengthTest (first : Bool) : Word := if first then 526 else 630

/-- A zero remaining length count bypasses the numeric loop. -/
def lengthZero (first : Bool) : Word := if first then 689 else 1018

/-- The first nonzero byte enters the three-byte width check. -/
def lengthLimit (first : Bool) : Word := if first then 533 else 637

/-- Consuming a leading zero advances the length cursor by one.
Exhaustion skips the accumulation loop. -/
theorem lengthSkip (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data)
    (start : r (scanStart first) = word off) (count : r (scanCount first) = word (z + 1))
    (read : UserSpan p.readable (data + word off) 1) (small : z ≤ 127)
    (head : m (data + word off) = 0) :
    CheckedArrives p ⟨base + lengthTest first, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if z = 0 then lengthZero first else lengthTest first) ∧
      t.mem = m ∧ t.fsBase = fs ∧
      t.regs = put (put r (scanStart first) (word (off + 1))) (scanCount first) (word z)) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  have sub : word (z + 1) - 1 = word z := by
    rw [show (1 : Word) = word 1 from rfl, Tokenizer.word_sub (by omega)]
    simp
  have add : word off + 1 = word (off + 1) := (BitVec.ofNat_add off 1).symm
  cases first <;>
    simp only [lengthTest, lengthZero, scanStart, scanCount, Bool.false_eq_true, ↓reduceIte]
      at * <;> x86_block code
  all_goals
    simp only [start, src, BitVec.reduceAdd, zeroAdd, addZero]
    refine ⟨read, ?_⟩
    rw [Btcd.RiscV.readByte, head, ite_eq_left (by decide)]
    x86_block code
    simp only [start, count, sub, add]
    by_cases last : z = 0
    · rw [ite_eq_left last, ite_eq_left (by simp [last, word])]
      exact ⟨(ex.2 _ (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩
    have diff : word (z + 1) ≠ 1 := by
      intro eq
      have := congrArg BitVec.toNat eq
      simp [word] at this
      omega
    rw [ite_eq_right last, ite_eq_right (by simpa using diff)]
    exact ⟨(ex.2 _ (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
