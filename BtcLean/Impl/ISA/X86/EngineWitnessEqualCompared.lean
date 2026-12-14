import BtcLean.Impl.ISA.X86.EngineWitnessEqualMemory

/-!
  # The checked comparison of the two x86-64 P2PKH operands

  Checked claims:
  * The two scriptSig pushes and the actual locking commitment
    reach opcodeEqual +118 with two items left on the stack.
  * The runtime return has AL equal to one exactly when the key
    matches the commitment, for all three scratch choices.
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

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)


/-- The first two entries remain occupied while the other two
slices and their backing bytes can still be read. -/
def ComparisonAt (sig h : List UInt8) (signature key : Script.Token) (s t : State) : Prop :=
  Compared s t ∧ SliceAt t.mem (window 0 + 288) (window 2) 2 1003 ∧
  HashOperands t.mem sig h signature key ∧
  ((t.regs 0).truncate 8 = 1 ↔ Hash160.hash160 key.data = h)

/-- Carry the reached invocation and its bit through the three
independent primitive responses without selecting a verdict. -/
def Comparison (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  let m := DigestLayout.memory i count sig (Script.payToPubKeyHashScript h)
  EqualReady i count sig h signature key fun _ z =>
    ∃ s t, EqualCall m sig h signature key z s ∧ ComparisonAt sig h signature key s t

/-- The checked comparison consumes the committed hash and the
digest computed from the second scriptSig payload. It returns one
in AL exactly when these twenty bytes agree. -/
theorem equalCompared (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    Comparison i count sig h signature key := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have short := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have ok := DigestLayout.ordered valid fit small short
  have src := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlocking ok) unlock.parses small
  have ctx := Split.parsed (data := 0x9000) (by decide) (by decide)
    (SplitFixture.locking ok) (keyHashParses size) short
  rw [keyHashLength size] at ctx
  apply HashThrough.continueWith (equalDispatch valid fit unlock size)
  rintro _ _ _ _ ⟨origin, t, v, out, z, back, kept, path, ready, items,
    pushed, trace, again, operands, code, s, call⟩
  obtain ⟨second, both⟩ := call.both (DigestLayout.code ok 35 rfl (by decide +kernel))
  obtain ⟨result, test⟩ := both.compare call.2.2.2.2.2.2.2.1
  exact ⟨origin, t, v, out, z, back, kept, path, ready, items, pushed, trace, again,
    operands, code, s, result, call, test, test.main call.2.2.2.2.2.1,
    test.readback call src ctx size⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
