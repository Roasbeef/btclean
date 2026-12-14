import BtcLean.Impl.ISA.RV64.ExecutePop
import BtcLean.Script.Bool

/-!
  # The RV64 PopBool byte loop

  The signed length test precedes each one-byte load. Zero bytes
  advance the cursor. A nonzero byte terminates the scan and only
  a final 128 produces a false result on this branch.

  Checked claims:
  * A represented suffix returns its Script Boolean value with nil
    error and no memory changes, including negative and positive zero.
  * The successful nipN return initializes this scan at offset zero.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes : List UInt8} {i n : Nat}

private theorem byteEq (x y : UInt8) : word x.toNat = word y.toNat ↔ x = y := by
  rw [← BitVec.toNat_inj, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [← UInt8.toNat_inj]
  have hx : x.toNat < 2 ^ 8 := x.toBitVec.isLt
  have hy : y.toNat < 2 ^ 8 := y.toBitVec.isLt
  omega

/-- The byte scan from an in-range index through the checked
return agrees with castToBool on the remaining slice. -/
theorem castScan (mapped : Mapped btcdRV64PopBoolBase btcdRV64PopBool m)
    (ex : TextAccess p btcdRV64PopBoolBase btcdRV64PopBool.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8)
    (ptr : r 10 = data) (size : r 11 = word n) (idx : r 5 = word i)
    (len : i + bytes.length = n) (limit : n < 2 ^ 63)
    (read : Span p.readable data n)
    (view : ∀ j (hj : j < bytes.length),
      readLE m (data + word (i + j)) 1 = word bytes[j].toNat) :
    RunToRet (some p) ⟨btcdRV64PopBoolBase + 62, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 24 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = (if Script.castToBool bytes then 1 else 0) ∧
      t.regs 11 = 0 ∧ t.regs 12 = 0) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64PopBoolBase btcdRV64PopBool.size) :=
    Need.some.mpr ex
  induction bytes generalizing i r with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at len
    subst i
    rv_block mapped
    rw [idx, size, ite_eq_left (by simp)]
    rv_block mapped
    rw [top, saved]
    exact ⟨link, even, rfl, trivial⟩
  | cons b tail ih =>
    rw [List.length_cons, ← Nat.add_assoc] at len
    have before : i < n := by omega
    have take : DataAccess p.readable (data + word i) 1 :=
      ⟨Nat.mod_one _, read.field i 1 (by omega)⟩
    have current : readLE m (data + word i) 1 = word b.toNat := view 0 (by simp)
    rv_block mapped
    rw [idx, size, word_signed limit, word_signed (by omega), ite_eq_right (by simp [before])]
    rv_block mapped
    rw [ptr, idx]
    refine ⟨take, ?_⟩
    rw [current]
    by_cases z : b = 0
    · subst b
      rw [ite_eq_left (by decide), Script.castToBool_zero_cons]
      rv_block mapped 62
      refine ih (i := i + 1) top ptr size ?_ (by omega) ?_
      · rw [idx]
        exact (BitVec.ofNat_add ..).symm
      · intro j hj
        rw [Nat.add_assoc, Nat.add_comm 1 j]
        exact view (j + 1) (by simpa)
    have neq : word b.toNat ≠ (0 : Word) := mt (byteEq b 0).mp z
    rw [ite_eq_right (by rw [beq_iff_eq]; exact neq)]
    rv_block mapped
    rw [idx, size, ← len, word_pred]
    have test : word i = word (i + tail.length) ↔ tail = [] := by
      rw [← BitVec.toNat_inj, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        ← List.length_eq_zero_iff]
      omega
    by_cases last : tail = []
    · rw [ite_eq_right (by simpa using test.mpr last)]
      rv_block mapped
      have sign : word b.toNat = (128 : Word) ↔ b = 128 := byteEq b 128
      by_cases neg : b = 128
      · rw [ite_eq_right (by simpa using sign.mpr neg)]
        rv_block mapped
        rv_block mapped
        subst b tail
        rw [top, saved]
        exact ⟨link, even, rfl, trivial, trivial, rfl, trivial⟩
      rw [ite_eq_left (by simpa using mt sign.mp neg)]
      rv_block mapped
      rv_block mapped
      rw [top, saved]
      refine ⟨link, even, rfl, trivial, trivial, ?_, trivial⟩
      simp [Script.castToBool, last, z, neg]
    rw [ite_eq_left (by simpa using mt test.mp last)]
    rv_block mapped
    rv_block mapped
    rw [top, saved]
    refine ⟨link, even, rfl, trivial, trivial, ?_, trivial⟩
    rw [Script.castToBool_nonzero_prefix _ _ z last]
    rfl

/-- A successful nipN return carrying the pointer and length of a
represented slice initiates the byte scan at its first byte. -/
theorem leavePopPayload (mapped : Mapped btcdRV64PopBoolBase btcdRV64PopBool m)
    (ex : TextAccess p btcdRV64PopBoolBase btcdRV64PopBool.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) (nil : r 13 = 0)
    (ptr : r 10 = data) (size : r 11 = word bytes.length) (limit : bytes.length < 2 ^ 63)
    (read : Span p.readable data bytes.length)
    (view : ∀ j (hj : j < bytes.length), readLE m (data + word j) 1 = word bytes[j].toNat) :
    RunToRet (some p) ⟨btcdRV64PopBoolBase + 36, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 24 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = (if Script.castToBool bytes then 1 else 0) ∧
      t.regs 11 = 0 ∧ t.regs 12 = 0) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64PopBoolBase btcdRV64PopBool.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [nil, ite_eq_right (by decide)]
  rv_block mapped
  refine castScan (i := 0) (bytes := bytes) mapped ex ?_ saved even link ?_ ?_ rfl
    (Nat.zero_add _) limit read ?_
  · exact top
  · exact ptr
  · exact size
  simpa only [Nat.zero_add]

end BtcLean.Impl.ISA.RV64.Execute
