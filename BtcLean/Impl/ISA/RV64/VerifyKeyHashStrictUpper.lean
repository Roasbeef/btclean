import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictZero
import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictWide
import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictMarker

/-!
  # RV64 follows the second measured INTEGER

  The second scan handles one optional sign byte and then
  selects its copy or the reset block. A prior overflow does
  not change the source range or the count.

  Checked claims:
  * The fitting copy preserves the original marker.
  * The wide branch reaches the zeroing code without a copy.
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

/-- With a nonempty significant suffix the only possible sign byte
is skipped once. Register eight remains the original marker. -/
theorem signByte {stop : Word}
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (held : PairHeld r q) (src : q 9 + q 22 = ptr) (len : q 23 = word (pad + body.length))
    (pos : 0 < body.length) (small : pad ≤ 1) (lt : pad + body.length < 128)
    (range : Core.ScriptRange m ptr stop (shortContent body pad))
    (lo : 0x4000000 ≤ ptr.toNat) (hi : stop.toNat ≤ 0x90000000) :
    ∃ next, CheckedTrace permissions ⟨site true, q, m⟩ ⟨site true, next, m⟩ ∧
      PairHeld r next ∧ next 8 = q 8 ∧ next 9 + next 22 = ptr + word pad ∧
      next 23 = word body.length := by
  have span := range.span
  simp only [shortContent, List.length_append, List.length_replicate] at span
  rcases (show pad = 0 ∨ pad = 1 by omega) with rfl | rfl
  · rw [Nat.zero_add] at len
    exact ⟨q, .refl, held, rfl, src.trans (BitVec.add_zero _).symm, len⟩
  rw [Nat.add_comm] at len
  obtain ⟨t, path, pc, live, flag, off, size, mem⟩ := advance mapped ex held src len pos
    (by omega) (pairAccess (by omega)) range.opcode
  refine ⟨t.regs, ?_, live, flag, off, size⟩
  have eq : t = ⟨site true, t.regs, m⟩ := by
    conv => lhs; change State.mk t.pc t.regs t.mem
    rw [pc, mem]
    rfl
  exact eq ▸ path

/-- The original upper payload and its width select the exact
second copy or the first instruction of the reset block. -/
theorem upper {stop : Word}
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (held : PairHeld r q) (src : q 9 + q 22 = ptr) (len : q 23 = word (pad + body.length))
    (part : StrictPart body pad) (lt : pad + body.length < 128)
    (range : Core.ScriptRange m ptr stop (shortContent body pad))
    (lo : 0x4000000 ≤ ptr.toNat) (hi : stop.toNat ≤ 0x90000000) :
    CheckedArrives permissions ⟨site true, q, m⟩ (fun t =>
      PairHeld r t.regs ∧ t.mem = m ∧
      if body.length ≤ 32 then t.pc = coreRV64MemcpyPLTBase ∧
        Args true (ptr + word pad) body.length t.regs ∧ t.regs 8 = q 8
      else t.pc = coreRV64ParseDerLaxBase + 350) := by
  have span := range.span
  simp only [shortContent, List.length_append, List.length_replicate] at span
  obtain ⟨small, size, good⟩ := part
  by_cases nil : body.length = 0
  · have one : pad = 1 := by omega
    have eq := List.length_eq_zero_iff.mp nil
    subst pad body
    obtain ⟨t, path, pc, args, live, flag, same⟩ :=
      rightZero mapped ex held src len (pairAccess (by omega)) range.opcode
    exact ⟨t, path, live, same, pc, args, flag⟩
  have pos : 0 < body.length := by omega
  obtain ⟨u, path, live, flag, off, width⟩ :=
    signByte mapped ex held src len pos small lt range lo hi
  have data := payload range
  have stopEq := data.span
  have access := pairAccess (addr := ptr + word pad) (by omega)
  have head := nonzeroHead data pos good
  by_cases fit : body.length ≤ 32
  · obtain ⟨t, go, pc, args, held, keep, mem⟩ :=
      rightCall mapped ex live off width ⟨pos, fit⟩ access head
    refine ⟨t, path.trans go, held, mem, ?_⟩
    rw [ite_eq_left fit]
    exact ⟨pc, args, keep.trans flag⟩
  obtain ⟨t, go, pc, held, mem⟩ :=
    rightWide mapped ex live off width (by omega) (by omega) access head
  refine ⟨t, path.trans go, held, mem, ?_⟩
  rw [ite_eq_right fit]
  exact pc

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict
