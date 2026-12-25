import BtcLean.Impl.ISA.Core.RowsInput
import BtcLean.Impl.ISA.X86.CoreTaprootRunPieces
import BtcLean.Impl.ISA.X86.WitnessScriptLeaveCode
import BtcLean.Script.Spend.WitnessProgram

/-!
  # The size of the witness in x86-64 VerifyWitnessProgram

  The signature checks of a tapscript have a budget that depends on the
  serialized size of the witness. Core adds up the sizes in a loop.

  Checked claims:
  * The loop adds the size of each item and of its length prefix.
  * With the prefix of the count this is the size of the reference.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Script (witnessSerializedSize)
open Witness (Linked programEntry)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs src cur stop a : Word} {r : Nat → Word} {f : Flags}
  {rows : List StackRow} {i left l acc : Nat}

/-- The number of bytes of a length or count below 2^16. -/
def prefixSize (l : Nat) : Nat := if l ≤ 252 then 1 else 3

/-- The size of the items with their length prefixes. -/
def rowsSize (rows : List StackRow) : Nat :=
  (rows.map fun row => prefixSize row.bytes.length + row.bytes.length).sum

/-- One more item adds its size and the size of its length prefix. -/
theorem rowsSize_cons (row : StackRow) (rest : List StackRow) : rowsSize (row :: rest) =
    prefixSize row.bytes.length + row.bytes.length + rowsSize rest := rfl

/-- It is the size of the encoding of the number. -/
theorem prefixSize_eq (small : l < 2 ^ 16) :
    (CompactSize.encode (UInt64.ofNat l)).length = prefixSize l := by
  have value : (UInt64.ofNat l).toNat = l := UInt64.toNat_ofNat_of_lt' (by
    change l < 2 ^ 64
    omega)
  unfold CompactSize.encode prefixSize
  simp only [UInt64.lt_iff_toNat_lt, value]
  by_cases short : l ≤ 252
  · rw [ite_eq_left (by change l < 253; omega), ite_eq_left short]
    rfl
  · rw [ite_eq_right (by change ¬l < 253; omega), ite_eq_left (by change l < 65536; omega),
      ite_eq_right short, List.length_cons, CompactSize.encodeFixedWidth_length]

/-- The loop adds up the serialized size of the witness. -/
theorem witnessSize (few : rows.length ≤ 2048) (short : ∀ row ∈ rows, row.bytes.length ≤ 32768) :
    witnessSerializedSize (rows.map StackRow.bytes) = prefixSize rows.length + rowsSize rows := by
  unfold witnessSerializedSize rowsSize
  rw [List.length_map, prefixSize_eq (by omega), List.map_map]
  congr 2
  refine List.map_congr_left fun row mem => ?_
  have := short row mem
  exact congrArg (· + row.bytes.length) (prefixSize_eq (by omega))

/-- The registers that the loop uses. -/
def weightRegs : List Nat := [0, 1, 2, 6, 8, 9]

/-- The prefix in RDX and the bytes are added. -/
private theorem weightAdd {w : Nat} (linked : Linked p m) (at_ : r 1 = cur) (size : r 2 = word w)
    (length : r 6 = word l) (last : r 8 = a + word l) (first : r 9 = a) (small : l ≤ 32768)
    (sum : r 0 = word acc) :
    CheckedArrives p ⟨programEntry + 2587, r, f, m, fs⟩ (fun t =>
      t.pc = programEntry + 2602 ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs 1 = cur + 24#64 ∧
      t.regs 0 = word (acc + (w + l)) ∧ (∀ j, j ≠ 0 → j ≠ 1 → t.regs j = r j)) := by
  have ex := (runPiece linked .weight).2
  replace linked := (runPiece linked .weight).1
  simp only [RunPiece.image] at linked ex
  rw [show programEntry + 2587 = RunPiece.weight.base + 28 by decide]
  by_cases zero : l = 0
  · subst zero
    have none : a + word 0 = a := BitVec.add_zero a
    x86_steps 1 linked ex linked [sum, size, last, first, none, beq_self_eq_true, ↓reduceIte]
    x86_steps 1 linked ex linked [at_] 43
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl,
      Counts.add acc w, fun j zero one => by simp [put_apply, zero, one]⟩
  · have same : (a == a + word l) = false :=
      Bool.beq_comm.trans (Counts.differ a (by omega) (by omega))
    x86_steps 1 linked ex linked [sum, size, last, first, same, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex linked [at_, length] 43
    refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl, ?_,
      fun j zero one => by simp [put_apply, zero, one]⟩
    simp [put_apply, Counts.add]

/-- One item is added. -/
private theorem weightRow (linked : Linked p m) (at_ : r 1 = cur) (end_ : r 7 = stop)
    (more : cur ≠ stop) (read : UserSpan p.readable cur 24) (first : readLE m cur 8 = a)
    (last : readLE m (cur + 8#64) 8 = a + word l) (small : l ≤ 32768) (sum : r 0 = word acc) :
    CheckedArrives p ⟨programEntry + 2602, r, f, m, fs⟩ (fun t =>
      t.pc = programEntry + 2602 ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs 1 = cur + 24#64 ∧
      t.regs 0 = word (acc + (prefixSize l + l)) ∧ (∀ j ∉ weightRegs, t.regs j = r j)) := by
  have whole := linked
  have ex := (runPiece linked .weight).2
  replace linked := (runPiece linked .weight).1
  simp only [RunPiece.image] at linked ex
  rw [show programEntry + 2602 = RunPiece.weight.base + 43 by decide]
  have r0 : UserSpan p.readable cur 8 := by simpa using read.field 0 8 (by decide)
  have r8 := read.field 8 8 (by decide)
  have test : (cur == stop) = false := beq_eq_false_iff_ne.mpr more
  have limit : (252#64 : Word).toNat = 252 := by decide
  x86_steps 1 linked ex linked [at_, end_, test, Bool.false_eq_true, ↓reduceIte]
  x86_steps 1 linked ex linked [at_, first, last, Counts.distance, limit,
    Counts.value (show l < 2 ^ 64 by omega)]
  rw [show (decide (l < 252) || word l == 252#64) = decide (l ≤ 252) from
    Counts.upTo (k := 252) (by omega) (by decide)]
  have wide : (decide (l < (65535#64).toNat) || word l == 65535#64) = true :=
    (Counts.upTo (k := 65535) (by omega) (by decide)).trans (decide_eq_true (by omega))
  -- Both sizes of the prefix are added by the same code.
  have tail {g : Nat → Word} {f' : Flags} (size : g 2 = word (prefixSize l)) (g1 : g 1 = cur)
      (g6 : g 6 = word l) (g8 : g 8 = a + word l) (g9 : g 9 = a) (g0 : g 0 = word acc)
      (kept : ∀ j ∉ weightRegs, g j = r j) :
      CheckedArrives p ⟨RunPiece.weight.base + 28#64, g, f', m, fs⟩ (fun t =>
        t.pc = RunPiece.weight.base + 43#64 ∧ t.fsBase = fs ∧ t.mem = m ∧
        t.regs 1 = cur + 24#64 ∧ t.regs 0 = word (acc + (prefixSize l + l)) ∧
        (∀ j ∉ weightRegs, t.regs j = r j)) := by
    obtain ⟨go, t, path, pc, tls, same, r1, r0, regs⟩ :=
      weightAdd (f := f') (fs := fs) whole g1 size g6 g8 g9 small g0
    refine ⟨go, t, path, pc, tls, same, r1, r0, fun j out => ?_⟩
    have := out
    simp only [weightRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at this
    exact (regs j this.1 this.2.1).trans (kept j out)
  by_cases short : l ≤ 252
  · simp only [short, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex linked [] 28
    refine tail (by simp [put_apply, prefixSize, short, word]) ?_ ?_ ?_ ?_ ?_ fun j out => ?_
    all_goals simp [put_apply, at_, sum]
    simp only [weightRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at out
    simp [out]
  · simp only [short, decide_false, Bool.not_false, ↓reduceIte]
    x86_steps 1 linked ex linked [Counts.value (show l < 2 ^ 64 by omega), wide, ↓reduceIte]
    x86_steps 1 linked ex linked [] 28
    refine tail (by simp [put_apply, prefixSize, short, word]) ?_ ?_ ?_ ?_ ?_ fun j out => ?_
    all_goals simp [put_apply, at_, sum]
    simp only [weightRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at out
    simp [out]

/-- The items from the present one on are added. -/
theorem weightRows (linked : Linked p m) (at_ : r 1 = src + word (24 * i))
    (end_ : r 7 = src + word (24 * rows.length)) (few : rows.length ≤ 2048)
    (items : ∀ i (lt : i < rows.length), RowNow p.readable m (src + word (24 * i)) rows[i])
    (count : i + left = rows.length) (sum : r 0 = word acc) :
    CheckedArrives p ⟨programEntry + 2602, r, f, m, fs⟩ (fun t =>
      t.pc = programEntry + 2651 ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 0 = word (acc + rowsSize (rows.drop i)) ∧ (∀ j ∉ weightRegs, t.regs j = r j)) := by
  induction left generalizing i r f acc with
  | zero =>
    obtain rfl : i = rows.length := by omega
    have ex := (runPiece linked .weight).2
    replace linked := (runPiece linked .weight).1
    simp only [RunPiece.image] at linked ex
    rw [show programEntry + 2602 = RunPiece.weight.base + 43 by decide]
    x86_steps 1 linked ex linked [at_, end_, beq_self_eq_true, ↓reduceIte] 92
    refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, ?_, fun _ _ => rfl⟩
    simpa [rowsSize] using sum
  | succ left hyp =>
    have item := items i (by omega)
    have more : src + word (24 * i) ≠ src + word (24 * rows.length) := by
      rw [ne_eq, BitVec.add_right_inj, ← BitVec.toNat_inj, Counts.value (by omega),
        Counts.value (by omega)]
      omega
    obtain ⟨go, t, path, pc, tls, same, r1, r0, regs⟩ := weightRow (f := f) (fs := fs) linked at_
      end_ more item.read item.first item.last item.small sum
    obtain ⟨pcT, rT, fT, mT, fsT⟩ := t
    dsimp only at *
    subst pc tls same
    obtain ⟨-, v, path', pc', tls', same', r0', regs'⟩ := hyp (r := rT) (f := fT) (i := i + 1)
      (r1.trans (by rw [BitVec.add_assoc, show (24#64 : Word) = word 24 from rfl, Counts.add,
        Nat.mul_add_one])) ((regs 7 (by decide)).trans end_) (by omega) r0
    refine ⟨go, v, path.trans path', pc', tls', same', ?_, fun j out =>
      (regs' j out).trans (regs j out)⟩
    rw [r0', List.drop_eq_getElem_cons (by omega : i < rows.length), rowsSize_cons, Nat.add_assoc]

end BtcLean.Impl.ISA.X86.CoreTaproot
