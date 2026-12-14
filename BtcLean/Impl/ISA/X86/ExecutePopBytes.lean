import BtcLean.Impl.ISA.X86.ExecutePop
import BtcLean.Script.Bool

/-!
  # Boolean conversion in x86-64 btcd PopBool

  The byte loop tests the first nonzero byte for negative zero only
  if the index names the last byte. An exhausted loop yields false.

  Checked claims:
  * The index visits only readable bytes within the item.
  * The linked loop computes castToBool for items up to 520 bytes.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t u : State}
  {ordinal count : Word} {f : Flags}


variable {i n : Nat} {byte : UInt8}

/-- The index loop returns at the PopBool epilogue with the Boolean
in RAX, the original memory and the caller's stack pointer. -/
def Scans (r : Nat → Word) (fs : Word) (m : Memory) (bytes : List UInt8)
    (t : State) : Prop :=
  t.pc = btcdAMD64PopBoolBase + 88 ∧ t.mem = m ∧ t.fsBase = fs ∧
  t.regs 0 = (if Script.castToBool bytes then 1 else 0) ∧
  ∀ j, j = 4 ∨ 6 < j → t.regs j = r j

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero _
private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add _

private theorem zeroByte (x : UInt8) :
    ((x.toBitVec.zeroExtend 64).truncate 8 |>.signExtend 64 |>.truncate 32 |>.zeroExtend 64) = 0 ↔
      x = 0 := by
  rw [← UInt8.toBitVec_inj]
  change _ ↔ x.toBitVec = 0
  bv_decide

private theorem nonzero (mapped : Mapped btcdAMD64PopBoolBase btcdAMD64PopBool m)
    (ex : UserSpan p.executable btcdAMD64PopBoolBase btcdAMD64PopBool.size)
    (idx : r 1 = word i) (total : r 3 = word n)
    (value : r 2 = byte.toBitVec.zeroExtend 64) (nz : byte ≠ 0)
    (len : n = i + bytes.length + 1) (bound : n ≤ 520) :
    CheckedArrives p ⟨btcdAMD64PopBoolBase + 61, r, f, m, fs⟩
      (Scans r fs m (byte :: bytes)) := by
  x86_block mapped
  have last : word i = word n + (-1) ↔ bytes = [] := by
    rw [len, word_pred, ← BitVec.toNat_inj, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      ← List.length_eq_zero_iff]
    omega
  have ne : (!(word i == word n + (-1))) = true ↔ bytes ≠ [] := by
    simpa using not_congr last
  simp only [idx, total, zeroAdd, ne]
  by_cases h : bytes = []
  · rw [ite_eq_right (not_not.mpr h)]
    x86_block mapped
    subst bytes
    rw [value]
    have neg : (!(byte.toBitVec.zeroExtend 64 <<< 56 ==
        BitVec.zeroExtend 64 (-128 : BitVec 8) <<< 56)) = true ↔ byte ≠ 128 := by
      simp only [Ne, ← UInt8.toBitVec_inj]
      change _ ↔ ¬byte.toBitVec = 128
      bv_decide
    by_cases sign : byte = 128
    · rw [ite_eq_right (fun h => neg.mp h sign)]
      x86_block mapped
      subst byte
      refine ⟨(ex.2 88 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, ?_⟩
      intro j hj
      simp [put_apply, show j ≠ 0 by omega, show j ≠ 6 by omega]
    rw [ite_eq_left (neg.mpr sign)]
    x86_block mapped
    refine ⟨(ex.2 88 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, ?_, ?_⟩
    · simp [Script.castToBool, nz, sign, put_apply]
    intro j hj
    simp [put_apply, show j ≠ 0 by omega, show j ≠ 6 by omega]
  rw [ite_eq_left h]
  x86_block mapped
  refine ⟨(ex.2 88 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Script.castToBool_nonzero_prefix byte bytes nz h]
    rfl
  intro j hj
  simp [put_apply, show j ≠ 0 by omega, show j ≠ 6 by omega]

private theorem readByteAt (mapped : Mapped btcdAMD64PopBoolBase btcdAMD64PopBool m)
    (ex : UserSpan p.executable btcdAMD64PopBoolBase btcdAMD64PopBool.size)
    (idx : r 1 = word i) (total : r 3 = word n) (ptr : r 0 = data)
    (value : m (data + word i) = byte.toBitVec)
    (read : UserSpan p.readable data n) (lt : i < n) (bound : n ≤ 520) :
    CheckedArrives p ⟨btcdAMD64PopBoolBase + 48, r, f, m, fs⟩ (fun t =>
      t.pc = (if byte = 0 then btcdAMD64PopBoolBase + 45 else btcdAMD64PopBoolBase + 61) ∧
      t.mem = m ∧ t.fsBase = fs ∧ t.regs 2 = byte.toBitVec.zeroExtend 64 ∧
      ∀ j, j ≠ 2 → t.regs j = r j) := by
  x86_block mapped
  rw [idx, total]
  rw [ite_eq_right (by
    simp [word_signed (n := i) (by omega), word_signed (n := n) (by omega)]
    omega)]
  x86_block mapped
  simp only [ptr, idx, addZero, zeroAdd, readByte, value, beq_iff_eq, zeroByte]
  refine ⟨read.field i 1 (by omega), ?_⟩
  have target : (if byte = 0 then btcdAMD64PopBoolBase + 45 else
      btcdAMD64PopBoolBase + 61).toNat < 2 ^ 47 := by split <;> decide
  refine ⟨target, _, .refl, rfl, rfl, rfl, rfl, ?_⟩
  intro j hj
  simp [put_apply, hj]

/-- Starting at a live index or at exhaustion, the linked scanner
computes the Boolean value of the remaining bytes. -/
theorem scanPop (mapped : Mapped btcdAMD64PopBoolBase btcdAMD64PopBool m)
    (ex : UserSpan p.executable btcdAMD64PopBoolBase btcdAMD64PopBool.size)
    (idx : r 1 = word i) (total : r 3 = word n) (ptr : r 0 = data)
    (read : UserSpan p.readable data n) (bound : n ≤ 520) (len : n = i + bytes.length)
    (contents : ∀ j (h : j < bytes.length), m (data + word (i + j)) = bytes[j].toBitVec) :
    CheckedArrives p ⟨btcdAMD64PopBoolBase + 48, r, f, m, fs⟩ (Scans r fs m bytes) := by
  induction bytes generalizing i r f with
  | nil =>
    have eq : n = i := by simpa using len
    x86_block mapped
    rw [idx, total, eq, ite_eq_left (by simp)]
    x86_block mapped 88
    refine ⟨(ex.2 88 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, ?_⟩
    intro j hj
    simp [put_apply, show j ≠ 0 by omega]
  | cons x xs ih =>
    rw [List.length_cons, ← Nat.add_assoc] at len
    obtain ⟨valid, ⟨pc, rs, flags, heap, seg⟩, start, dest, same, tls, value, held⟩ :=
      readByteAt (fs := fs) (f := f) (byte := x) mapped ex idx total ptr (contents 0 (by simp))
        read (by omega) bound
    dsimp only at dest same tls value held
    subst heap seg
    have current := (held 1 (by decide)).trans idx
    have size := (held 3 (by decide)).trans total
    by_cases zero : x = 0
    · subst x
      rw [ite_eq_left rfl] at dest
      subst pc
      refine ⟨valid, ?_⟩
      suffices tail : CheckedArrives p ⟨btcdAMD64PopBoolBase + 45, rs, flags, m, fs⟩
          (Scans r fs m xs) by
        obtain ⟨_, t, path, post⟩ := tail
        exact ⟨t, start.trans path, post⟩
      x86_block mapped 48
      have rest (j : Nat) (h : j < xs.length) :
          m (data + word (i + 1 + j)) = xs[j].toBitVec := by
        rw [show i + 1 + j = i + (j + 1) by omega]
        exact contents (j + 1) (by simpa)
      have step : rs 1 + 1 = word (i + 1) := by
        rw [current, word, word, BitVec.ofNat_add]
        rfl
      refine ArrivesWith.mono (mode := some p)
        (ih (r := put rs 1 (rs 1 + 1)) step size ((held 0 (by decide)).trans ptr)
          (by omega) rest) ?_
      rintro t ⟨addr, mem, thread, value, keep⟩
      refine ⟨addr, mem, thread, value, ?_⟩
      intro j h
      rw [keep j h, put_apply, ite_eq_right (by omega)]
      exact held j (by omega)
    rw [ite_eq_right zero] at dest
    subst pc
    obtain ⟨_, t, path, addr, mem, thread, value, keep⟩ :=
      nonzero (fs := fs) (f := flags) mapped ex current size value zero len bound
    exact ⟨valid, t, start.trans path, addr, mem, thread, value,
      fun j h => (keep j h).trans (held j (by omega))⟩

end BtcLean.Impl.ISA.X86.Execute
