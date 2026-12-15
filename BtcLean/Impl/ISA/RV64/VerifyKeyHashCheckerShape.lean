import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerLength
import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerReturn

/-!
  # Joining the public key branches in the checker

  The zero-size tag case takes the early exit. The two other cases
  both compare the selected size with the original vector length.

  Checked claims:
  * The branch into the key copy is taken exactly when the SEC1 tag
    selects the actual key length.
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

/-- A correctly sized tag reaches the copy with the complete key
length. All other tags and sizes reach the zero-return block. -/
theorem checkerShape {tag : UInt8}
    (mapped : Text.Mapped coreRV64CheckECDSASignatureBase coreRV64CheckECDSASignature m)
    (ex : TextAccess permissions coreRV64CheckECDSASignatureBase
      coreRV64CheckECDSASignature.size)
    (held : CheckerLoaded r q address n)
    (read : DataAccess permissions.readable address 1)
    (first : readLE m address 1 = word tag.toNat)
    (pos : 0 < n) (bound : n ≤ 520) :
    CheckedArrives permissions ⟨coreRV64CheckECDSASignatureBase + 48, q, m⟩ (fun t =>
      t.pc = coreRV64CheckECDSASignatureBase + (if n = Spend.keySize tag then 146 else 106) ∧
      CheckerLive r t.regs ∧
      (n = Spend.keySize tag → t.regs 16 = address ∧ t.regs 12 = word n ∧
        t.regs 8 = r 10 ∧ t.regs 9 = r 11 ∧ t.regs 19 = r 13 ∧ t.regs 18 = r 14) ∧
      t.mem = m) := by
  obtain ⟨u, path, pc, regs, args, mem⟩ := checkerTag mapped ex held read first
  by_cases unknown : Spend.keySize tag = 0
  · have wrong : n ≠ Spend.keySize tag := by omega
    rw [ite_eq_left unknown] at pc
    exact ⟨u, path, by rw [ite_eq_right wrong, pc], regs.1,
      fun h => (wrong h).elim, mem⟩
  rw [ite_eq_right unknown] at pc
  have limit : Spend.keySize tag ≤ 65 := by
    unfold Spend.keySize
    split_ifs <;> decide
  obtain ⟨count, size⟩ := args unknown
  obtain ⟨v, steps, site, live, lo, len, obj, sig, code, version, same⟩ :=
    checkerLength (path.mapped mapped ex.2) ex regs size count bound limit
  rw [← pc] at steps
  exact ⟨v, path.trans steps, site, live,
    fun good => ⟨lo, by rw [len, good], obj, sig, code, version⟩, same.trans mem⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
