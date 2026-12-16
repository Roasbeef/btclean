import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerTransferred

/-!
  # The final mode byte in the RV64 signature copy

  A nonempty vector ends with the hash mode. The end pointer can
  therefore move back one byte even when that leaves an empty signature.

  Checked claims:
  * The end-minus-one address is valid and holds the exact hash mode.
  * The remaining range represents the original signature without that byte.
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

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)
open Verify (child)

open Core.SequencePool (headers)
open VerifySequenceFixture (readable regs releases)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open Tokenizer (Keeps)

variable {out : State}

open VerifyWitness (allocate)
open Core.SequencePool (signatureBuffer)

/-- Removing the hash mode leaves the original signature prefix
and a readable mode byte at the shortened end. -/
theorem signatureModeByte {method : UInt8}
    (h : Core.ScriptRange m signatureBuffer (signatureBuffer + word signature.length) signature)
    (last : signature.getLast? = some method) (bound : signature.length ≤ 520) :
    let endByte := signatureBuffer + word signature.length + -1
    endByte = signatureBuffer + word signature.dropLast.length ∧
    DataAccess permissions.readable endByte 1 ∧ readLE m endByte 1 = word method.toNat ∧
    Core.ScriptRange m signatureBuffer endByte signature.dropLast := by
  obtain ⟨prior, rfl⟩ := List.getLast?_eq_some_iff.mp last
  have fits : prior.length + 1 ≤ 520 := by simpa using bound
  have cut : signatureBuffer + word (prior ++ [method]).length + -1 =
      signatureBuffer + word prior.length := by
    rw [List.length_append, List.length_singleton, ← Core.Copy.succWord]
    simp [BitVec.add_assoc]
  have tail := h.drop (k := prior.length) (by simp)
  rw [List.drop_left] at tail
  have addr : signatureBuffer.toNat = 0x4600000 := rfl
  have len : (signatureBuffer + word prior.length).toNat =
      signatureBuffer.toNat + prior.length := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : prior.length < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  dsimp only
  rw [cut, List.dropLast_concat]
  refine ⟨rfl, ⟨Nat.mod_one _, ?_⟩, tail.opcode, len, by omega, ?_⟩
  · have span := poolSpan (p := signatureBuffer + word prior.length) (n := 1) (by omega)
    exact span.mono fun _ a => a.1
  intro i hi
  rw [h.contents i (by simp; omega), List.getElem_append_left hi]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
