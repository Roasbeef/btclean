import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteScan

/-!
  # All token boundaries of the RV64 legacy deletion scan

  After the first two opcodes the scanner either consumes the 21-byte
  push or retains it in full. The final two opcodes are never deleted.

  Checked claims:
  * DeleteScan.prefix copies DUP and HASH160.
  * DeleteScan.unchanged retains all 25 bytes for a different signature.
  * DeleteScan.shortened leaves exactly four opcodes for a matching signature.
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

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}


open BtcLean.Script (payToPubKeyHashScript)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- No push encoding of the signature can match either leading
opcode. Both are copied to the beginning of the result. -/
theorem DeleteScan.prefix (h : DeleteScan hash signature [] data 0 0 198 s t)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    ∃ u, DeleteScan hash signature [118, 169] data 2 0 198 s u := by
  obtain ⟨a, first⟩ := h.retain (n := 1) size bound (by simp [DeleteCursor])
    (by decide) (by simp) rfl (by decide) (by decide)
  have one : lockSlice hash 0 1 = [118] := by rw [lockSlice, Spend.keyHashEncoding size]; rfl
  rw [one] at first
  obtain ⟨u, second⟩ := first.retain (n := 1) size bound (by simp [DeleteCursor])
    (by decide) (by simp) rfl (by decide) (by decide)
  have two : lockSlice hash 1 1 = [169] := by rw [lockSlice, Spend.keyHashEncoding size]; rfl
  rw [two] at second
  exact ⟨u, second⟩

omit supplied in
private theorem penultimate (size : hash.length = 20) : lockSlice hash 23 1 = [136] := by
  rw [lockSlice, Spend.keyHashTail size]
  rfl

omit supplied in
private theorem finalOpcode (size : hash.length = 20) : lockSlice hash 24 1 = [172] := by
  rw [lockSlice, show 24 = 23 + 1 by rfl, ← List.drop_drop, Spend.keyHashTail size]
  rfl

/-- A different signature leaves every byte of the original script
in the temporary result and the final deletion count at zero. -/
theorem DeleteScan.unchanged (h : DeleteScan hash signature [118, 169] data 2 0 198 s t)
    (size : hash.length = 20) (bound : signature.length ≤ 520) (ne : signature ≠ hash) :
    ∃ u, DeleteScan hash signature (payToPubKeyHashScript hash) data 25 0 536 s u := by
  obtain ⟨a, third⟩ := h.retain (n := 21) size bound (by simp [DeleteCursor])
    (by decide) (by simp [ne]) rfl (by decide) (by decide)
  have push : lockSlice hash 2 21 = 20 :: hash := by
    rw [lockSlice, Spend.keyHashEncoding size]
    change 20 :: (hash ++ [136, 172]).take 20 = _
    rw [← size, List.take_left]
  rw [push] at third
  obtain ⟨b, fourth⟩ := third.retain (n := 1) size bound (by simp [DeleteCursor])
    (by decide) (by simp) rfl (by decide) (by simp [size])
  rw [penultimate size] at fourth
  obtain ⟨c, fifth⟩ := fourth.retain (n := 1) size bound (by simp [DeleteCursor])
    (by decide) (by simp) rfl (by decide) (by simp [size])
  rw [finalOpcode size] at fifth
  have eq : (([118, 169] ++ 20 :: hash) ++ [136]) ++ [172] = payToPubKeyHashScript hash := by
    simp [Spend.keyHashEncoding size]
  rw [eq] at fifth
  exact fifth.endScript size bound (le_of_eq (Spend.keyHashLength size))

/-- An equal signature leaves only DUP, HASH160, EQUALVERIFY and
CHECKSIG in the local result, with a single deletion. -/
theorem DeleteScan.shortened (h : DeleteScan hash hash [118, 169] data 2 0 198 s t)
    (size : hash.length = 20) :
    ∃ u, DeleteScan hash hash [118, 169, 136, 172] data 25 1 536 s u := by
  obtain ⟨a, fourth⟩ := h.remove size (by decide)
  rw [penultimate size] at fourth
  obtain ⟨b, fifth⟩ := fourth.retain (n := 1) size (by omega) (by simp [DeleteCursor])
    (by decide) (by simp) rfl (by decide) (by decide)
  rw [finalOpcode size] at fifth
  exact fifth.endScript size (by omega) (by decide)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
