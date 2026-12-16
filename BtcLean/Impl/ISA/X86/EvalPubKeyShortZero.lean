import BtcLean.Impl.ISA.X86.EvalPubKeyShortStart

/-!
  # The two checked padding loops in the x86-64 DER parser

  Each test reads the next byte at the current offset. A zero
  advances the source by one and shortens the remaining payload.
  A positive significant length prevents an empty field.

  Checked claims:
  * Both loops take a checked back edge after each leading zero.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base fs data off n : Word} {first : Bool}

/-- The first loop walks RCX. The second walks RDI. -/
def scanStart (first : Bool) : Nat := if first then 1 else 7

/-- RDX and RSI hold the respective remaining lengths. -/
def scanCount (first : Bool) : Nat := if first then 2 else 6

/-- Each loop reads one byte at its own comparison site. -/
def scanTest (first : Bool) : Word := if first then 302 else 350

/-- The next zero is skipped while at least one significant byte remains. -/
theorem scanZero (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data)
    (start : r (scanStart first) = off) (count : r (scanCount first) = n)
    (read : UserSpan p.readable (data + off) 1)
    (head : m (data + off) = 0) (more : n ≠ 1) :
    CheckedArrives p ⟨base + scanTest first, r, f, m, fs⟩ (fun t =>
      t.pc = base + scanTest first ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs = put (put r (scanStart first) (off + 1)) (scanCount first) (n - 1)) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  cases first <;>
    simp only [scanTest, scanStart, scanCount, Bool.false_eq_true, ↓reduceIte] at * <;>
    x86_block code
  all_goals
    simp only [start, src, BitVec.reduceAdd, zeroAdd, addZero]
    refine ⟨read, ?_⟩
    rw [Btcd.RiscV.readByte, head, ite_eq_left (by decide)]
    x86_block code
    simp only [start, count]
    rw [ite_eq_right (by simpa using more)]
  · exact ⟨(ex.2 350 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩
  exact ⟨(ex.2 302 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
