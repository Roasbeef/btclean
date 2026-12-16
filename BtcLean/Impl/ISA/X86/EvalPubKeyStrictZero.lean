import BtcLean.Impl.ISA.X86.EvalPubKeyShortEnd

/-!
  # A zero INTEGER at the last measured byte

  The strict encoding of zero is a single zero byte. Removing it
  exhausts the field before either copy can read another byte.

  Checked claims:
  * Both checked scans advance exactly once and leave count zero.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open VectorFrame (zeroAdd addZero)
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Impl.ISA.Scan (Framed)
set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base fs data : Word} {first : Bool} {a : List UInt8} {off total z : Nat}

/-- The last zero byte exhausts the declared integer and transfers
directly to its copy site with length zero. -/
theorem scanLastZero (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data)
    (start : r (scanStart first) = word off) (count : r (scanCount first) = 1)
    (read : UserSpan p.readable (data + word off) 1)
    (head : m (data + word off) = 0) :
    CheckedArrives p ⟨base + scanTest first, r, f, m, fs⟩ (fun t =>
      t.pc = base + copySite first ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs = put (put r (scanStart first) (word (off + 1))) (scanCount first) 0) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  cases first <;>
    simp only [scanTest, scanStart, scanCount, copySite, Bool.false_eq_true, ↓reduceIte] at * <;>
    x86_block code
  all_goals
    simp only [start, src, BitVec.reduceAdd, zeroAdd, addZero]
    refine ⟨read, ?_⟩
    rw [Btcd.RiscV.readByte, head, ite_eq_left (by decide)]
    x86_block code
    simp only [start, count]
    rw [ite_eq_left (by decide), word, word, BitVec.ofNat_add]
  · exact ⟨(ex.2 800 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩
  exact ⟨(ex.2 699 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
