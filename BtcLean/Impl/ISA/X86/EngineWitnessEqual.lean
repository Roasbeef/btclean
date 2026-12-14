import BtcLean.Impl.ISA.X86.EngineWitnessEqualReady
import BtcLean.Impl.ISA.X86.EngineWitnessEqualCode

/-!
  # The x86-64 caller before OP_EQUALVERIFY

  Checked claims:
  * For each primitive scratch choice the checked loop reaches the
    comparison at byte 23 with the complete operands and loaded code.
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

/-- The checked push and depth test share the original engine,
HASH160 replies, script bytes and comparison code. -/
def EqualReadyIn (m : Memory) (i : Nat) (sig h : List UInt8) (signature key : Script.Token)
    (next : State → State → Prop) : Prop :=
  let pk := Script.payToPubKeyHashScript h
  HashThroughIn m i sig h signature key fun post =>
    HashOrigin m i sig h post.mem ∧
    ∃ t v out z, HashBack post t ∧ PublishedStack m t.mem sig signature key ∧
      CheckedTrace permissions t v ∧ PushReady live m old 0 (window 0) (window 2)
        0x7318 0x5000 0x6000 0x9000 1 pk 2 25 3 2 2 v ∧ HashItems v.mem sig signature key ∧
      PushedHash m sig h signature key v out ∧ CheckedTrace permissions out z ∧
      PushReady live m old 0 (window 0) (window 2)
        0x7318 0x5000 0x6000 0x9000 1 pk 23 25 4 3 2 z ∧
      HashOperands z.mem sig h signature key ∧ EqualCode z.mem ∧ next post z

/-- The original caller supplies the zero-filled memory at the same Step. -/
def EqualReady (i count : Nat) (sig h : List UInt8) (signature key : Script.Token)
    (next : State → State → Prop) : Prop :=
  EqualReadyIn (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
    i sig h signature key next

/-- For the selected two pushes and a twenty-byte locking commitment,
Step is ready to process OP_EQUALVERIFY with four items. -/
theorem equalReady (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    EqualReady i count sig h signature key (fun _ _ => True) := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have short := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have ok := DigestLayout.ordered valid fit small short
  have first := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlocking ok) unlock.parses small
  have second := Split.parsed (data := 0x9000) (by decide) (by decide)
    (SplitFixture.locking ok) (keyHashParses size) short
  rw [keyHashLength size] at second
  apply HashThrough.continueWith (keyHashPushed valid fit unlock size)
  rintro _ _ _ _ ⟨origin, t, v, out, back, kept, path, ready, items, pushed⟩
  obtain ⟨z, trace, again, operands⟩ := origin.equalReady ready pushed (DigestLayout.setup ok)
    (DigestLayout.executeCode ok) (DigestLayout.parser ok) first second size
  exact ⟨origin, t, v, out, z, back, kept, path, ready, items, pushed, trace,
    again, operands, (equalCode ok).after again.kept, trivial⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
