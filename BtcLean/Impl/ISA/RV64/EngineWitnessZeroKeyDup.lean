import BtcLean.Impl.ISA.RV64.EngineWitnessFlagDup
import BtcLean.Impl.ISA.Spend.ZeroKeyPush
import BtcLean.Impl.ISA.RV64.ExecuteZeroKeyDup

/-!
  # The empty key reaches HASH160 on RV64

  Checked claims:
  * The flagged constructor executes both pushes and OP_DUP.
  * The three resulting slots retain the actual signature and two
    copies of the original empty key.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE State)
open Spend SpendImages TokenizerImages Tokenizer
open RV64.NewEngine RV64.Execute

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature : Script.Token} {op : UInt8}
  {m : Memory} {flags : Script.Flags} {s t : State}

/-- The flagged constructor reaches the second locking opcode with
the signature and both copies of the empty public key on the stack. -/
theorem Constructed.duplicateZeroKey
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : ZeroKeyPush sig signature op) (size : hash.length = 20) :
    ∃ t, Duplicated m sig hash signature ⟨op, []⟩ s t := by
  let pk := Script.payToPubKeyHashScript hash
  let r := registers flags i pk
  have enc : pk = 118 :: 169 :: 20 :: (hash ++ [136, 172]) := keyHashEncoding size
  have length : pk.length = 25 := keyHashLength size
  have small := seq.length.trans (by decide : 530 ≤ 10000)
  have short : pk.length ≤ 10000 := by omega
  have pos := seq.nonempty
  have first := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlockingIn ok) seq.parses small
  have second : ParseInput permissions live m old (r 27) (r 10) (r 12)
      (118 :: 169 :: 20 :: (hash ++ [136, 172])) := by
    rw [← enc]
    exact Split.parsed (data := 0x9000) (by decide) (by decide)
      (SplitFixture.lockingIn ok) (keyHashParses size) short
  have drop : DropImages permissions live old m :=
    ⟨DigestLayout.reloadIn ok 42 rfl (text 35 rfl (by decide +kernel)),
      DigestLayout.reloadIn ok 18 rfl (text 22 rfl (by decide +kernel)),
      DigestLayout.reloadIn ok 11 rfl (text 18 rfl (by decide +kernel)),
      DigestLayout.reloadIn ok 55 rfl (descriptor 43 rfl (by decide +kernel))⟩
  have clean := (btcdFlagArgument_clean flags).1
  have guard : readLE m (r 27 + 16) 8 = 0x7000 := DigestLayout.guardIn ok
  unfold Constructed at built
  obtain ⟨away, frame, array, _⟩ := Split.callsAt _ _ _ _ _ built
  obtain ⟨u, via, start, items, t, trace, next, original, top, copy, _, keep⟩ :=
    executeZeroKeyPairDupHolding (r := r) (ra := 0x5000)
      (pk := 169 :: 20 :: (hash ++ [136, 172]))
      built (DigestLayout.setupIn ok).1 (execution ok) (DigestLayout.imageIn ok) first second
      (DigestLayout.codeIn ok 26 rfl (by decide +kernel))
      (DigestLayout.codeIn ok 37 rfl (by decide +kernel))
      (DigestLayout.codeIn ok 43 rfl (by decide +kernel))
      (fun _ _ => outside (by decide) (by decide)) (by rw [guard]; decide) Dup.frame
      (readable (by decide)) rfl stackClear apart away frame array drop dropLive
      (priorSpan (by decide)) (priorSpan (by decide)) (conversion _) clean pos small seq
      (by simp) (by rw [← enc]; rfl) (enc ▸ short)
  have cap : (r 12).toNat = 25 := by
    change (word pk.length).toNat = 25
    rw [length]
    decide
  have raw : (word sig.length).toNat = sig.length := by simp [word]; omega
  rw [← enc, cap] at start next
  rw [raw] at items original top copy
  exact ⟨t, u, via, start, items, trace, next, original, top, copy,
    keep (separate (by decide) (by decide) (by decide))⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
