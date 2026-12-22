import BtcLean.Impl.ISA.RV64.EngineWitnessFlagLayout
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagView
import BtcLean.Impl.ISA.RV64.EngineWitnessDigestStart

/-!
  # RV64 Execute from the flagged constructor through OP_DUP

  The public Execute call starts with the engine that NewEngine
  returned. The script switch tests CLEANSTACK, which is clear in
  every consensus combination. The other bits stay in the engine.

  Checked claims:
  * DUP preserves the empty signature and duplicates the nonempty key.
  * Both unlocking pushes and OP_DUP reach the following Step with
    the signature and two copies of the second push.
  * The constructor's fixed fields and the original script headers survive.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE State)
open Spend SpendImages TokenizerImages Tokenizer
open RV64.NewEngine RV64.Execute

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature key : Script.Token}
  {m : Memory} {flags : Script.Flags} {s t : State}

/-- This run starts with the actual returned object and ends at the
next Step with the two original payloads and the duplicated key. -/
def Duplicated (m : Memory) (sig hash : List UInt8) (signature key : Script.Token)
    (s t : State) : Prop :=
  let pk := Script.payToPubKeyHashScript hash
  ∃ u, ViaConversion permissions (prior 5) respond (btcdRV64DropNBase + 82) 28 0x5b0457 46
      (invoke s 0x5000) u ∧
    PushReady live m old (window 0) (window 2) 0x5000 0x6000 0x9000 1 pk 0 25 2 0 0 u ∧
    PushItems permissions live m old (window 2) 0xc000 sig.length [signature, key] u.mem ∧
    CheckedTrace permissions u t ∧
    PushReady live m old (window 0) (window 2) 0x5000 0x6000 0x9000 1 pk 1 25 3 1 1 t ∧
    PushItem permissions live m old (window 2) 0xc000 0 0 sig.length signature t.mem ∧
    PushItem permissions live m old (window 2) 0xc000 1 signature.byteSize sig.length key t.mem ∧
    PushItem permissions live m old (window 2) 0xc000 2 signature.byteSize sig.length key t.mem ∧
    Locked (window 0) (window 1) s.mem t.mem

/-- The wrapper, loop and Step all come from the installed verifier layout. -/
theorem execution {pk : List UInt8}
    (ok : Segment.Installed m (DigestLayout.parts i count sig pk)) :
    Images permissions live old m :=
  ⟨DigestLayout.reloadIn ok 29 rfl (text 27 rfl (by decide +kernel)),
    DigestLayout.reloadIn ok 30 rfl (text 28 rfl (by decide +kernel)),
    DigestLayout.reloadIn ok 28 rfl (text 26 rfl (by decide +kernel))⟩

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
    executeInitialPairDupHolding (r := r) (ra := 0x5000)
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
  obtain ⟨_, _, _, _, _, _, _, _, _, held⟩ := path
  exact built.view.after held.1

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
