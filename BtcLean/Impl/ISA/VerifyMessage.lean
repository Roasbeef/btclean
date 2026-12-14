import BtcLean.Impl.ISA.RuntimeData
import BtcLean.Impl.ISA.StackImages

/-!
  # The btcd verification failure message

  The string helper concatenates bytes from its incoming memory.
  Both callers supply the name from the OP_EQUALVERIFY record
  followed by the suffix selected by the verification helper.

  Checked claims:
  * The result contains exactly the original strings in order.
  * The concatenation changes no byte outside its result buffer.
  * The two pinned image pairs spell the same 21-byte failure message.
-/

namespace BtcLean.Impl.ISA.VerifyMessage

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.SpendImages

variable {m : Memory} {dest len : Word} {parts : List (Word × Word)}
  {protect readable : Word → Prop}

/-- The concatenation's byte count is the sum of the incoming lengths. -/
theorem length (m : Memory) (parts : List (Word × Word)) :
    (message m parts).length = messageSize parts := by
  induction parts with
  | nil => rfl
  | cons p ps ih =>
    change (stringBytes m p.1 p.2.toNat ++ message m ps).length = _
    rw [List.length_append, ih]
    simp [messageSize, stringBytes]

/-- Copy the incoming strings in order, using the original memory
for all argument reads. -/
def write (m : Memory) (dest : Word) (parts : List (Word × Word)) : Memory :=
  fun x => if h : (x - dest).toNat < messageSize parts then
    (message m parts)[(x - dest).toNat]'(by rw [length]; exact h)
  else m x

/-- The service preserves every read outside the result. -/
theorem framed (m : Memory) (dest : Word) (parts : List (Word × Word)) :
    Framed m (write m dest parts) dest (messageSize parts) := by
  intro a n clear
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (fun j hj => clear j (by omega))]
    simp only [write, dite_eq_right (Nat.not_lt.mpr (clear n (by omega)))]

/-- The result size and the nonoverlapping storage establish the
ordinary Go string postcondition, including every source byte. -/
theorem made (storage : Storage protect readable dest len.toNat)
    (size : len.toNat = messageSize parts) :
    MadeString protect readable m (write m dest parts) parts dest len := by
  refine ⟨storage, size, ?_⟩
  apply List.ext_getElem
  · rw [stringBytes, List.length_ofFn, length, size]
  intro i hi hj
  simp only [stringBytes, List.getElem_ofFn]
  have fit : i < messageSize parts := hj.trans_le (length m parts).le
  have off : (dest + word i - dest).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by rw [← size] at fit; exact fit.trans len.isLt)]
  simp only [write, off, dite_eq_left fit]

/-- The expected ASCII error description has no trailing terminator. -/
def bytes : List (BitVec 8) := "OP_EQUALVERIFY failed".toUTF8.data.toList.map UInt8.toBitVec

private theorem mappedBytes {a : Word} {data : Array (BitVec 8)}
    (image : Mapped a data m) : stringBytes m a data.size = data.toList := by
  apply List.ext_getElem
  · simp only [stringBytes, List.length_ofFn, Array.length_toList]
  intro i hi hj
  simp only [stringBytes, List.getElem_ofFn, Array.getElem_toList]
  have h : i < data.size := by simpa using hj
  simpa [getElem!_pos data i h, word] using image i h

/-- The RV64 caller supplies the linked opcode name and failure suffix. -/
theorem rv64 (name : Mapped btcdRV64EqualVerifyNameBase btcdRV64EqualVerifyName m)
    (tail : Mapped btcdRV64VerifyFailedBase btcdRV64VerifyFailed m) :
    message m [(btcdRV64EqualVerifyNameBase, 14), (btcdRV64VerifyFailedBase, 7)] = bytes := by
  change stringBytes m _ btcdRV64EqualVerifyName.size ++
    (stringBytes m _ btcdRV64VerifyFailed.size ++ []) = bytes
  rw [mappedBytes name, mappedBytes tail]
  decide +kernel

/-- The x86-64 caller supplies the linked opcode name and failure suffix. -/
theorem amd64 (name : Mapped btcdAMD64EqualVerifyNameBase btcdAMD64EqualVerifyName m)
    (tail : Mapped btcdAMD64VerifyFailedBase btcdAMD64VerifyFailed m) :
    message m [(btcdAMD64EqualVerifyNameBase, 14), (btcdAMD64VerifyFailedBase, 7)] = bytes := by
  change stringBytes m _ btcdAMD64EqualVerifyName.size ++
    (stringBytes m _ btcdAMD64VerifyFailed.size ++ []) = bytes
  rw [mappedBytes name, mappedBytes tail]
  decide +kernel

end BtcLean.Impl.ISA.VerifyMessage
