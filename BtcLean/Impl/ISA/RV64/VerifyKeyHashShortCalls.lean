import BtcLean.Impl.ISA.RV64.VerifyKeyHashShortPayloads

/-!
  # Both RV64 scans reach their measured copy calls

  The padding length counts the zero iterations. The next load
  sees the first significant byte in the same original input
  and selects the call that copies the remaining bytes.

  Checked claims:
  * The copy reads the unpadded suffix at the exact advanced pointer.
  * Both the count and the destination agree with the checked registers.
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

variable {ptr address array : Word} {script signature key : List UInt8} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {a b c d e f g : State} {left right body : List UInt8}
  {pad skip : Nat}


/-- After the first call the second offset and length remain live.
After the second call the flag reports that neither field overflowed. -/
def Saved (upper : Bool) (old q : Nat → Word) : Prop :=
  if upper then q 8 = 0 else q 22 = old 22 ∧ q 23 = old 23

/-- The checked scan ends at the linked memcpy stub with the
original significant bytes, reached link and measured slot. -/
theorem call {upper : Bool} {old : Nat → Word} {stop : Word}
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (atByte : Cursor upper r old q ptr (pad + body.length))
    (fit : 0 < body.length ∧ body.length ≤ 32) (lt : pad + body.length < 128)
    (nonzero : body.head? ≠ some 0)
    (range : Core.ScriptRange m ptr stop (shortContent body pad))
    (lo : 0x4000000 ≤ ptr.toNat) (hi : stop.toNat ≤ 0x90000000) :
    CheckedArrives permissions ⟨site upper, q, m⟩ (fun t =>
      t.pc = coreRV64MemcpyPLTBase ∧ Args upper (ptr + word pad) body.length t.regs ∧
      PairHeld r t.regs ∧ Saved upper old t.regs ∧ t.mem = m) := by
  obtain ⟨next, path, cursor⟩ := scan mapped ex atByte fit.1 lt range lo hi
  have data := payload range
  have head := nonzeroHead data fit.1 nonzero
  have span := range.span
  have stopEq := data.span
  simp only [shortContent, List.length_append, List.length_replicate] at span
  have access := pairAccess (addr := ptr + word pad) (by omega)
  cases upper
  · obtain ⟨z, go, pc, args, live, idx, len, mem⟩ := leftCall mapped ex cursor fit access head
    exact ⟨z, path.trans go, pc, args, live, ⟨idx, len⟩, mem⟩
  obtain ⟨z, go, pc, args, live, flag, mem⟩ := rightCall mapped ex cursor fit access head
  exact ⟨z, path.trans go, pc, args, live, flag, mem⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Every measured significant range inside the signature buffer
can be copied from the reached stub, with the supplied memory image. -/
theorem copied {upper : Bool} {stop : Word}
    (args : Args upper (ptr + word pad) body.length s.regs)
    (pc : s.pc = coreRV64MemcpyPLTBase) (image : ScriptImage script s.mem)
    (size : script.length ≤ 10000) (fit : 0 < body.length ∧ body.length ≤ 32)
    (range : Core.ScriptRange s.mem ptr stop (shortContent body pad))
    (lo : 0x4000000 ≤ ptr.toNat) (hi : stop.toNat ≤ 0x90000000) :
    ∃ t, Moved upper (ptr + word pad) body.length s t := by
  have span := range.span
  have bound := (payload range).span
  simp only [shortContent, List.length_append, List.length_replicate] at span
  exact args.invoke pc image size fit (by omega)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short
