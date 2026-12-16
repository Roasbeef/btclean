import BtcLean.Impl.ISA.RV64.VerifyKeyHashShortCursor

/-!
  # Skipping all leading zeros of either RV64 INTEGER

  The number of encoded zeros bounds the loop. Each step consumes
  one byte of the source and preserves the entire memory.

  Checked claims:
  * The scan stops at the first significant byte with the correct remaining length.
  * Every load lies within the measured readable range.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}

open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)
open Core.SecpParse (ShortPair shortContent shortBody compactField shortByte)
open VerifySequencePool (respond move)
open BtcLean.Impl.ISA.TokenizerImages

variable {ptr address array : Word} {hash signature key : List UInt8} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {a b c d e f g : State} {left right body : List UInt8}
  {pad skip : Nat}


/-- Skipping a measured prefix of zeros reaches the same load again,
now pointing at the significant bytes. Each step preserves the source. -/
theorem scan {upper : Bool} {old : Nat → Word} {stop : Word}
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (atByte : Cursor upper r old q ptr (pad + body.length))
    (pos : 0 < body.length) (lt : pad + body.length < 128)
    (range : Core.ScriptRange m ptr stop (shortContent body pad))
    (lo : 0x4000000 ≤ ptr.toNat) (hi : stop.toNat ≤ 0x90000000) :
    ∃ next, CheckedTrace permissions ⟨site upper, q, m⟩ ⟨site upper, next, m⟩ ∧
      Cursor upper r old next (ptr + word pad) body.length := by
  induction pad generalizing ptr q with
  | zero =>
    rw [Nat.zero_add] at atByte
    rw [show ptr + word 0 = ptr from BitVec.add_zero _]
    exact ⟨q, .refl, atByte⟩
  | succ k ih =>
    rw [show k.succ + body.length = (k + body.length) + 1 by omega] at atByte
    rw [shortContent, List.replicate_succ, List.cons_append] at range
    have span := range.span
    simp only [List.length_cons, List.length_append, List.length_replicate] at span
    have access := pairAccess (addr := ptr) (by omega)
    obtain ⟨mid, stepTrace, head⟩ :=
      step mapped ex atByte (by omega) (by omega) access range.opcode
    have more : Core.ScriptRange m (ptr + 1) stop (shortContent body k) :=
      range.drop (k := 1) (by simp)
    have start : 0x4000000 ≤ (ptr + 1).toNat := by
      have eq := more.span
      simp only [shortContent, List.length_append, List.length_replicate] at eq
      omega
    obtain ⟨next, further, cursor⟩ := ih head (by omega) more start
    refine ⟨next, stepTrace.trans further, ?_⟩
    have add : ptr + word (k + 1) = ptr + 1 + word k := by
      rw [word, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 k), ← BitVec.add_assoc]
      rfl
    rw [add]
    exact cursor

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short
