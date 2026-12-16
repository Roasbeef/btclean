import BtcLean.Impl.ISA.X86.EvalPubKeyLaxLengthSkip

/-!
  # The first nonzero length byte

  Both length scans use the permission for the original signature
  slice and stop on the first significant length byte.

  Checked claims:
  * Either checked scan skips every padding byte and retains the
    measured width, including an exhausted length field.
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

open private positiveHead dropsZero from BtcLean.Impl.ISA.X86.EvalPubKeyShortScan

/-- A nonzero byte ends the padding scan without advancing the cursor. -/
theorem lengthHead (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data) (start : r (scanStart first) = word off)
    (read : UserSpan p.readable (data + word off) 1) (head : m (data + word off) ≠ 0) :
    CheckedArrives p ⟨base + lengthTest first, r, f, m, fs⟩ (fun t =>
      t.pc = base + lengthLimit first ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs = r) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  cases first <;>
    simp only [lengthTest, lengthLimit, scanStart, Bool.false_eq_true, ↓reduceIte] at * <;>
    x86_block code
  all_goals
    simp only [start, src, BitVec.reduceAdd, zeroAdd, addZero]
    refine ⟨read, ?_⟩
    erw [Btcd.RiscV.readByte, ite_eq_right (nonzeroHead head)]
    exact ⟨(ex.2 _ (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

/-- The checked loop removes all leading zeros from a nonempty
length field and visits no byte outside the signature. -/
theorem lengthWalk (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data) (read : UserSpan p.readable data total)
    (start : r (scanStart first) = word off) (count : r (scanCount first) = word (z + a.length))
    (payload : FieldAt m (data + word off) (shortContent a z))
    (bound : off + z + a.length ≤ total) (fit : z + a.length ≤ 127)
    (pos : 0 < z + a.length) (head : a.head? ≠ some 0) :
    CheckedArrives p ⟨base + lengthTest first, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if a.length = 0 then lengthZero first else lengthLimit first) ∧
      t.mem = m ∧ t.fsBase = fs ∧
      t.regs = put (put r (scanStart first) (word (off + z)))
        (scanCount first) (word a.length)) := by
  induction z generalizing off r f with
  | zero =>
    obtain ⟨ok, t, steps, pc, mem, thread, regs⟩ :=
      lengthHead (f := f) (fs := fs) code ex src start (read.field _ _ (by omega))
        (positiveHead (show FieldAt m (data + word off) a from payload) (by omega) head)
    rw [Nat.zero_add] at count
    refine ⟨ok, t, steps, ?_, mem, thread, ?_⟩
    · rw [ite_eq_right (by omega), pc]
    rw [regs, Nat.add_zero]
    funext j
    simp only [put]
    split_ifs with h k
    · rw [h, count]
    · rw [k, start]
    rfl
  | succ z ih =>
    obtain ⟨zero, tail⟩ := dropsZero payload
    rw [show z + 1 + a.length = z + a.length + 1 by omega] at count
    obtain ⟨ok, t, path, pc, mem, thread, regs⟩ :=
      lengthSkip (f := f) (fs := fs) code ex src start count
        (read.field _ _ (by omega)) (by omega) zero
    by_cases last : z + a.length = 0
    · obtain rfl : z = 0 := by omega
      rw [ite_eq_left last] at pc
      refine ⟨ok, t, path, ?_, mem, thread, ?_⟩
      · rw [ite_eq_left (by omega), pc]
      rw [regs, Nat.zero_add]
    rw [ite_eq_right last] at pc
    have source : t.regs 5 = data := by rw [regs]; cases first <;> exact src
    have next : t.regs (scanStart first) = word (off + 1) := by rw [regs]; cases first <;> rfl
    have n : t.regs (scanCount first) = word (z + a.length) := by rw [regs]; cases first <;> rfl
    obtain ⟨_, u, steps, endPc, endMem, endThread, endRegs⟩ :=
      ih (f := t.flags) source next n tail (by omega) (by omega) (by omega)
    rw [← pc, ← mem, ← thread] at steps
    refine ⟨ok, u, path.trans steps, endPc, endMem, endThread, ?_⟩
    rw [endRegs, regs, show off + 1 + z = off + (z + 1) by omega]
    funext j
    simp only [put]
    split_ifs <;> rfl

end BtcLean.Impl.ISA.X86.Eval.PubKey
