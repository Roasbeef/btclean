import BtcLean.Impl.ISA.X86.EngineWitnessHashPush

/-!
  # The x86-64 btcd stack before the P2PKH comparison

  Checked claims:
  * The caller pushes the locking script's actual 20-byte hash above
    the computed digest and the original scriptSig items.
  * Both operands and the two remaining opcodes are present at Step
    +331, before the depth check or the comparison.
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

/-- The same path from the selected caller through all primitive
responses reaches the completed 20-byte direct push at Step +331. -/
def KeyHashPushed (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  let pk := Script.payToPubKeyHashScript h
  let m := DigestLayout.memory i count sig pk
  HashThrough i count sig h signature key fun post =>
    HashOrigin m i sig h post.mem ∧
    ∃ t v out, HashBack post t ∧ PublishedStack m t.mem sig signature key ∧
      CheckedTrace permissions t v ∧ PushReady live m old 0 (window 0) (window 2)
        0x7318 0x5000 0x6000 0x9000 1 pk 2 25 3 2 2 v ∧ HashItems v.mem sig signature key ∧
      PushedHash m sig h signature key v out

/-- For any selected two pushes and 20-byte locking commitment,
the four items are present at cursor 23 with charge two. -/
theorem keyHashPushed (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    KeyHashPushed i count sig h signature key := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have short := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have ok := DigestLayout.ordered valid fit small short
  have first := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlocking ok) unlock.parses small
  have second := Split.parsed (data := 0x9000) (by decide) (by decide)
    (SplitFixture.locking ok) (keyHashParses size) short
  rw [keyHashLength size] at second
  apply HashThrough.continueWith (hashReady valid fit unlock size)
  rintro _ _ _ _ ⟨origin, t, v, back, kept, path, ready, items⟩
  obtain ⟨out, after⟩ := origin.push ready items (DigestLayout.setup ok)
    (DigestLayout.executeCode ok) (DigestLayout.parser ok) first second
    (DigestLayout.dispatchCode ok) size
  exact ⟨origin, t, v, out, back, kept, path, ready, items, after⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
