import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictZero
import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictWide

/-!
  # The lower RV64 field selects the copy or overflow path

  The two header reads already supply the second offset and
  length. The first field may consume its entire payload, fit a
  compact slot with a nonzero suffix or exceed that slot.

  Checked claims:
  * The original measured width determines the copy arguments or marker.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict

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

open Core.SecpParse (StrictFields StrictPart keptDigits)
open Short (Args Moved EmptySlot Cursor site payload nonzeroHead)

/-- The lower scan reaches exactly one copy for a fitting field,
including zero. A wide field reaches the second scan directly with
its marker set. Both branches preserve the second field's bounds. -/
theorem lower {old : Nat → Word} {stop : Word}
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (atByte : Cursor false r old q ptr (pad + body.length)) (next : old 23 ≠ 0)
    (part : StrictPart body pad) (lt : pad + body.length < 128)
    (range : Core.ScriptRange m ptr stop (shortContent body pad))
    (lo : 0x4000000 ≤ ptr.toNat) (hi : stop.toNat ≤ 0x90000000) :
    CheckedArrives permissions ⟨site false, q, m⟩ (fun t =>
      PairHeld r t.regs ∧ t.regs 22 = old 22 ∧ t.regs 23 = old 23 ∧ t.mem = m ∧
      if body.length ≤ 32 then t.pc = coreRV64MemcpyPLTBase ∧
        Args false (ptr + word pad) body.length t.regs
      else t.pc = site true ∧ t.regs 8 = 1) := by
  have span := range.span
  simp only [shortContent, List.length_append, List.length_replicate] at span
  obtain ⟨small, size, good⟩ := part
  by_cases nil : body.length = 0
  · have one : pad = 1 := by omega
    have eq := List.length_eq_zero_iff.mp nil
    subst pad body
    obtain ⟨t, path, pc, args, held, idx, len, same⟩ :=
      leftZero mapped ex atByte (pairAccess (by omega)) range.opcode
    exact ⟨t, path, held, idx, len, same, pc, args⟩
  have pos : 0 < body.length := by omega
  by_cases fit : body.length ≤ 32
  · obtain ⟨t, path, pc, args, held, kept, same⟩ :=
      Short.call mapped ex atByte ⟨pos, fit⟩ lt good range lo hi
    refine ⟨t, path, held, kept.1, kept.2, same, ?_⟩
    rw [ite_eq_left fit]
    exact ⟨pc, args⟩
  obtain ⟨u, path, cursor⟩ := Short.scan mapped ex atByte pos lt range lo hi
  have data := payload range
  have stopEq := data.span
  obtain ⟨t, go, pc, held, flag, idx, len, mem⟩ := leftWide mapped ex cursor
    (by omega) (by omega) next (pairAccess (by omega)) (nonzeroHead data pos good)
  refine ⟨t, path.trans go, held, idx, len, mem, ?_⟩
  rw [ite_eq_right fit]
  exact ⟨pc, flag⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict
