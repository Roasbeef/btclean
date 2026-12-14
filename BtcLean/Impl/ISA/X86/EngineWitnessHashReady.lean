import BtcLean.Impl.ISA.X86.EngineWitnessHashAgain

/-!
  # The direct push after HASH160 in x86-64 btcd

  Checked claims:
  * The linked Step loop reaches the 20-byte push with the original
    payloads, their digest, and the correct script index and charge.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

/-- Step resumes on the locking script's 20-byte push after returning
through all three callers and accepting the three-item depth. -/
def HashReady (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  let pk := Script.payToPubKeyHashScript h
  let m := DigestLayout.memory i count sig pk
  HashThrough i count sig h signature key fun post =>
    HashOrigin m i sig h post.mem ∧
    ∃ t v, HashBack post t ∧ PublishedStack m t.mem sig signature key ∧
      CheckedTrace permissions t v ∧ PushReady live m old 0 (window 0) (window 2)
        0x7318 0x5000 0x6000 0x9000 1 pk 2 25 3 2 2 v ∧ HashItems v.mem sig signature key

/-- The same selected two inputs and HASH160 result are present at
the next Step for every choice of scratch at the three primitives. -/
theorem hashReady (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    HashReady i count sig h signature key := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have short := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have ok := DigestLayout.ordered valid fit small short
  have first := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlocking ok) unlock.parses small
  have second := Split.parsed (data := 0x9000) (by decide) (by decide)
    (SplitFixture.locking ok) (keyHashParses size) short
  rw [keyHashLength size] at second
  apply HashThrough.continueWith (HashThrough.origin (hashStep valid fit unlock size))
  rintro ret post placed stack ⟨origin, t, back, kept⟩
  have fields := origin.restore stack.kept (DigestLayout.setup ok)
    (DigestLayout.executeCode ok) (DigestLayout.parser ok) second
  rw [← back.memory] at fields
  obtain ⟨v, path, ready, items⟩ := back.again kept fields first (DigestLayout.executeCode ok) size
  exact ⟨origin, t, v, back, kept, path, ready, items⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
