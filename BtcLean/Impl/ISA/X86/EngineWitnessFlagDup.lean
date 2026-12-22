import BtcLean.Impl.ISA.X86.EngineWitnessFlagLayout
import BtcLean.Impl.ISA.X86.EngineWitnessFlagView
import BtcLean.Impl.ISA.X86.EngineWitnessDigestCall

/-!
  # x86-64 Execute from the flagged constructor through OP_DUP

  The public Execute call starts with the engine that NewEngine
  returned. The script switch tests CLEANSTACK, which is clear in
  every consensus combination. The other bits stay in the engine.

  Checked claims:
  * DUP preserves the empty signature and duplicates the nonempty key.
  * Both unlocking pushes and OP_DUP reach the following Step with
    the signature and two copies of the second push.
  * The constructor's fixed fields and the original script headers survive.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open Spend SpendImages TokenizerImages Tokenizer
open RV64.EngineWitness (Segment old live window prior priorSpan)
open X86.NewEngine X86.Execute

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature key : Script.Token}
  {m : Memory} {flags : Script.Flags} {s t : State}

/-- This run starts with the actual returned object and ends at the
next Step with the two original payloads and the duplicated key. -/
def Duplicated (m : Memory) (sig hash : List UInt8) (signature key : Script.Token)
    (s t : State) : Prop :=
  let pk := Script.payToPubKeyHashScript hash
  ∃ u, ViaConversion permissions (prior 5) respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46
      (invoke s 0x5000) u ∧
    PushReady live m old 0 (window 0) (window 2) 0x7318 0x5000 0x6000 0x9000 1 pk 0 25 2 0 0 u ∧
    PushItems permissions u.mem (window 2) 0xc000 sig.length sig.length [signature, key] ∧
    CheckedTrace permissions u t ∧
    PushReady live m old 0 (window 0) (window 2) 0x7318 0x5000 0x6000 0x9000 1 pk 1 25 3 1 1 t ∧
    PushItem permissions t.mem (window 2) 0xc000 sig.length 0 sig.length 0 signature ∧
    PushItem permissions t.mem (window 2) 0xc000 sig.length signature.byteSize sig.length 1 key ∧
    PushItem permissions t.mem (window 2) 0xc000 sig.length signature.byteSize sig.length 2 key ∧
    LockFields (window 0) (window 1) s.mem t.mem ∧ readLE t.mem (window 0 + 168) 8 = 0

/-- The returned engine consumes the unlocking pair, then
duplicates the same second item even if the signature was OP_0. -/
theorem Constructed.duplicateInitial
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : InitialPushSequence sig [signature, key]) (size : hash.length = 20) :
    ∃ t, Duplicated m sig hash signature key s t := by
  let pk := Script.payToPubKeyHashScript hash
  let r := registers flags i pk
  have enc : pk = 118 :: 169 :: 20 :: (hash ++ [136, 172]) := keyHashEncoding size
  have length : pk.length = 25 := keyHashLength size
  have small := seq.pairLength.trans (by decide : 1050 ≤ 10000)
  have short : pk.length ≤ 10000 := by omega
  have pos : 0 < sig.length :=
    List.length_pos_of_ne_nil fun nil => absurd (seq.nil_iff.mp nil) (by simp)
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
    executeInitialPairDupHolding (r := r) (ra := 0x5000)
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

/-- On every consensus word, the checked Execute invocation consumes
the unlocking script, switches to its locking script and duplicates
the original key. The charged Step still holds the constructor fields. -/
theorem Constructed.duplicate
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : PushSequence sig [signature, key]) (size : hash.length = 20) :
    ∃ t, Duplicated m sig hash signature key s t := by
  exact Constructed.duplicateInitial built ok (.inl seq) size

/-- The same flags and copied transaction remain in the engine at
the first OP_HASH160 Step, before the hash handler has run. -/
theorem Duplicated.view (path : Duplicated m sig hash signature key s t)
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s) :
    ConstructorView m t.mem flags i := by
  obtain ⟨_, _, _, _, _, _, _, _, _, held, _⟩ := path
  exact built.view.after held

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
