import BtcLean.Impl.ISA.X86.EngineWitnessFlagDup
import BtcLean.Impl.ISA.Spend.ZeroKeyPush
import BtcLean.Impl.ISA.X86.ExecuteZeroKeyDup

/-!
  # The empty key reaches HASH160 on x86-64

  Checked claims:
  * The flagged constructor executes both pushes and OP_DUP.
  * The three resulting slots retain the actual signature and two
    copies of the original empty key.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open Spend SpendImages TokenizerImages Tokenizer
open RV64.EngineWitness (Segment old live window prior priorSpan)
open X86.NewEngine X86.Execute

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
  have parsed : Parses pk := keyHashParses size
  have second : ParseInput permissions live m old (r 14) (r 0) (r 1)
      (118 :: 169 :: 20 :: (hash ++ [136, 172])) := by
    rw [← enc]
    exact Split.parsed (data := 0x9000) (by decide) (by decide)
      (SplitFixture.lockingIn ok) parsed short
  have guard : readLE m (r 14 + 16) 8 = 0x7000 := ok.readField (i := 6) rfl
  unfold Constructed at built
  obtain ⟨u, via, start, items, fields, reset, _, t, trace, next, original, top, copy, _, keep⟩ :=
    executeZeroKeyPairDupHolding (r := r) (ra := 0x5000)
      (pk := 169 :: 20 :: (hash ++ [136, 172]))
      built (DigestLayout.setupIn ok) (DigestLayout.executeCodeIn ok) (DigestLayout.parserIn ok)
      first second (DigestLayout.dispatchCodeIn ok) (DigestLayout.codeIn ok 41 rfl
        (by decide +kernel)) Dup.frame (by rw [guard]; decide) rfl stackClear apart
      (Split.callsAt _ _ _ _ _ built).1 (DigestLayout.dropCodeIn ok)
      ⟨dropLive, priorSpan (by decide), priorSpan (by decide)⟩ (priorSpan (by decide))
      (conversion _) (btcdFlagArgument_clean flags).2 pos small seq (by simp)
      (by rw [← enc]; rfl) (enc ▸ short) (enc ▸ parsed)
  have cap : (r 1).toNat = 25 := by
    change (word pk.length).toNat = 25
    rw [length]
    decide
  have raw : (word sig.length).toNat = sig.length := by simp [word]; omega
  rw [← enc, cap] at start next
  rw [raw] at items original top copy
  exact ⟨t, u, via, start, items, trace, next, original, top, copy,
    fun a n read => (keep a n (KeyHash.FixedRead.dup (.inl read))).trans (fields a n read),
    (keep _ _ (KeyHash.FixedRead.dup (.inr ⟨rfl, rfl⟩))).trans reset⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
