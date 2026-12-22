import RattleIntegerJoin
import BtcLean.Impl.ISA.X86.EvalStrictBytes
import BtcLean.Script.Interpreter.Signature

/-!
  # Relating the linked checks to the independent Script predicate

  The shared byte witness includes the trailing signature hash type.
  The btcd method receives a length excluding that byte. Its two signed
  inner bounds are slightly stronger than the first Script bound alone.
  The subsequent total check implies the additional bound.

  Checked claims:
  * The Script encoding predicate agrees with the byte tests over the
    length excluding the final hash type.
  * A checked input turns these byte tests into the linked conditions.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word word_sub)

variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}

open BtcLean.Impl.ISA.X86.Eval.Strict (octet)

variable {sig : List UInt8} {n : Nat}

/-- With the last hash-type byte removed from the count, the Script
predicate is exactly the conjunction of the size, header, total and
two minimal integer checks. -/
theorem script_integer_test (len : sig.length = n + 1) :
    BtcLean.Script.isValidSignatureEncoding sig = true ↔
      let a := octet sig 3
      let b := octet sig (a + 5)
      8 ≤ n ∧ n ≤ 72 ∧ octet sig 0 = 48 ∧ octet sig 1 = n - 2 ∧
      a + 5 < n ∧ n = a + b + 6 ∧ octet sig 2 = 2 ∧
      MinimalInteger a (octet sig 4) (octet sig 5) ∧
      octet sig (a + 4) = 2 ∧ MinimalInteger b (octet sig (a + 6)) (octet sig (a + 7)) := by
  simp only [BtcLean.Script.isValidSignatureEncoding, octet,
    List.getD_eq_getElem?_getD, MinimalInteger, len, Nat.add_comm 5]
  split
  · simp only [Bool.false_eq_true, false_iff]
    omega
  · simp
    omega

private theorem measured (bytes : Eval.Strict.Bytes p m (r 3) sig) (i : Nat) (h : i < sig.length) :
    (m (r 3 + word i)).toNat = octet sig i := by
  rw [bytes.source i h]
  simp [octet, List.getD, h]

private theorem encoded_length (x : BitVec 8) (lo : 8 ≤ n) (hi : n ≤ 72) :
    x.zeroExtend 64 = word n - 2 ↔ x.toNat = n - 2 := by
  have eq : word n - 2 = word (n - 2) := word_sub (n := n) (i := 2) (by omega)
  rw [eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth_of_le (by decide),
    word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n - 2 < 2 ^ 64)]

/-- On the common measured signature bytes, the linked condition holds
exactly when verification is enabled and the Script predicate accepts
the full push, including the final hash-type byte. -/
theorem encoding_pass_iff (bytes : Eval.Strict.Bytes p m (r 3) sig) (len : sig.length = n + 1)
    (size : r 1 = word n) :
    EncodingPass n r m ↔ checksHeader (withFlags m r 2) ∧
      BtcLean.Script.isValidSignatureEncoding sig = true := by
  rw [script_integer_test len]
  by_cases lo : 8 ≤ n
  case neg => exact iff_of_false (fun h => lo h.1.2.1) (fun h => lo h.2.1)
  by_cases hi : n ≤ 72
  case neg => exact iff_of_false (fun h => hi h.1.2.2.1) (fun h => hi h.2.2.1)
  have zero : (m (r 3)).toNat = octet sig 0 := by
    simpa [word] using measured bytes 0 (by omega)
  have seq : m (r 3) = 0x30 ↔ octet sig 0 = 48 := by
    rw [← BitVec.toNat_inj, zero]; rfl
  have one : (m (r 3 + 1)).toNat = octet sig 1 := measured bytes 1 (by omega)
  have outer : (m (r 3 + 1)).zeroExtend 64 = r 1 - 2 ↔ octet sig 1 = n - 2 := by
    rw [size, encoded_length _ lo hi, one]
  have two : (m (r 3 + 2)).toNat = octet sig 2 := measured bytes 2 (by omega)
  have tag : m (r 3 + 2) = 2 ↔ octet sig 2 = 2 := by
    rw [← BitVec.toNat_inj, two]; rfl
  have first : firstLength m r = octet sig 3 := measured bytes 3 (by omega)
  have four : (m (r 3 + 4)).toNat = octet sig 4 := measured bytes 4 (by omega)
  have five : (m (r 3 + 5)).toNat = octet sig 5 := measured bytes 5 (by omega)
  simp only [EncodingPass, HeaderPass, InnerPass, seq, outer, tag, first, four, five, and_assoc]
  let a := octet sig 3
  by_cases inside : a + 5 < n
  case neg =>
    exact iff_of_false (fun h => inside h.2.2.2.2.2.1) (fun h => inside h.2.2.2.2.2.1)
  have second : secondLength a m r = octet sig (a + 5) := measured bytes (a + 5) (by omega)
  have marker := measured bytes (a + 4) (by omega)
  have start := measured bytes (a + 6) (by omega)
  unfold a at second marker start
  rw [second, marker, start]
  by_cases endIn : a + 7 < sig.length
  · have last := measured bytes (a + 7) endIn
    unfold a at last
    rw [last]
  unfold a at endIn
  unfold MinimalInteger
  omega

#assert_axioms script_integer_test
#assert_axioms encoding_pass_iff

end BtcLean.Impl.ISA.X86.Rattle
