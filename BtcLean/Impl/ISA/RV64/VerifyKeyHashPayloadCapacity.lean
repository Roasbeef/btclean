import BtcLean.Impl.ISA.RV64.VerifyKeyHashPayloadLoad

/-!
  # The RV64 signature capacity branch

  Core makes its inline decision after serializing the header. The
  payload and the header both contribute to the total storage needed.

  Checked claims:
  * The linked arithmetic computes the exact full length without wrap.
  * The allocation path is taken exactly above 28 bytes.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

/-- A signature fits inline precisely when its length plus the length
of its canonical header does not exceed 28. -/
def capacityPC (width n : Nat) : Word :=
  if 28 < width + n then coreRV64BuildSignatureScriptBase + 474
  else coreRV64BuildSignatureScriptBase + 122

/-- A three-byte or shorter header length is unchanged by the machine's
zero extension of its low 32 bits. -/
theorem headerWord (few : width ≤ 3) : word width <<< 32 >>> 32 = word width := by
  interval_cases width <;> rfl

/-- Adding the represented header and payload lengths does not wrap. -/
theorem payloadSum (bound : n ≤ 520) (few : width ≤ 3) :
    ((word width + word n).truncate 32).signExtend 64 = word (width + n) := by
  have eq : word width + word n = word (width + n) := (BitVec.ofNat_add _ _).symm
  rw [eq, Tokenizer.extend_small (by omega)]

/-- The payload bounds and return registers survive any change to
the volatile registers or the destination cursor in s0. -/
theorem PayloadRegs.after {a : Nat → Word} (held : PayloadRegs r ptr n q)
    (keep : ∀ j, j ∈ [2, 3, 4, 9, 18, 19, 21, 22, 23, 24, 25, 26, 27] → a j = q j) :
    PayloadRegs r ptr n a := by
  obtain ⟨⟨top, dst, guard, high⟩, first, len, low, last⟩ := held
  refine ⟨⟨(keep 2 (by decide)).trans top, (keep 18 (by decide)).trans dst,
    (keep 21 (by decide)).trans guard, ?_⟩, (keep 9 (by decide)).trans first,
    (keep 19 (by decide)).trans len, (keep 22 (by decide)).trans low,
    (keep 23 (by decide)).trans last⟩
  intro j hj
  refine (keep j ?_).trans (high j hj)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The linked builder reads the actual total length and branches only
when the complete encoding exceeds the inline storage limit. -/
theorem payloadCapacity
    (mapped : Text.Mapped coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript m)
    (ex : TextAccess permissions coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript.size)
    (held : PayloadRegs r ptr n q) (cap : q 14 = 28) (old : q 20 = word width)
    (bound : n ≤ 520) (few : width ≤ 3) :
    CheckedArrives permissions ⟨coreRV64BuildSignatureScriptBase + 106, q, m⟩ (fun t =>
      t.pc = capacityPC width n ∧ PayloadRegs r ptr n t.regs ∧ t.regs 8 = word width ∧
      t.regs 12 = 0 ∧ t.regs 15 = word (width + n) ∧ t.regs 20 = word width ∧
      t.mem = m) := by
  rv_window mapped ex
  rw [cap, old, held.2.2.2.1, headerWord few, payloadSum bound few]
  have total : (word (width + n)).toNat = width + n := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [total]
  refine ⟨_, .refl, ?_, held.after ?_, rfl, rfl, rfl, old, rfl⟩
  · simp [capacityPC]
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
