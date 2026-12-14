import BtcLean.Impl.ISA.X86.EngineWitnessHashBack

/-!
  # The selected key hash at the x86-64 Step depth check

  Checked claims:
  * From the original caller the handler returns nil through the
    actual dispatcher and opcode method. The three original primitive
    responses and the new digest header belong to this same run.
  * The next instruction is at Step +331, before the depth check.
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

/-- After publishing HASH160 and returning through all three linked
callers, Step sees the original two inputs and their new top digest. -/
def HashStep (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  let m := DigestLayout.memory i count sig (Script.payToPubKeyHashScript h)
  HashThrough i count sig h signature key fun post =>
    ∃ t, HashBack post t ∧ PublishedStack m t.mem sig signature key

/-- With the same selected input and any primitive scratch, OP_HASH160
returns nil to Step with the key's exact digest in the third slot. -/
theorem hashStep (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    HashStep i count sig h signature key := by
  have ok := DigestLayout.ordered valid fit (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide))
  apply HashThrough.continueWith (hashPublished valid fit unlock size)
  intro ret post placed stack _
  exact placed.leave stack (DigestLayout.code ok 24 rfl (by decide +kernel))
    (DigestLayout.dispatchCode ok)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
