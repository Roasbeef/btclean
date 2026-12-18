import SailVerifyKeyHashWriterOutputRows
import SailVerifyKeyHashWriterWitness

/-!
  # Pairing the effective output count and vector

  Checked claims:
  * At +710 the same writer has consumed the effective
    count, every included output and no later rows.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

open VerifySplitFixture.KeyHash.LegacyWriter
open VerifySplitFixture.KeyHash.LegacyWriter.Modes
open Tokenizer (word)

set_option maxRecDepth 65536

open Core.Legacy (outputCount)
open Core.Legacy (inputCount caller)
open BtcLean.Serialize


variable {bytes chunk hash signature : List UInt8} {s t u v w a b entry : State}
  {method : UInt8} {i j n : Nat} {ret : Word} {P Q : State → Prop}
  {body : TxBody} {tx : Tx} {input : TxIn} {coin : Coin} {token key : Script.Token}
  {size : hash.length = 20} {verdict : Bool} {ptr address array : Word}
  {next : State → State → Prop}
variable {coins : List Coin} {b : BtcLean.Block}
open Script.Sighash (isSingle)
variable {after : Continuation}

/-- The checked +690 caller sends the effective count and runs
the selected output loop to the actual lock-time site. -/
def Outputs (tx : Tx) (i : Nat) (hash signature : List UInt8) (method : UInt8)
    (size : hash.length = 20) (entry s : State) (next : State → Prop) : Prop :=
  let n := outputCount tx.body i method.toUInt32
  let bytes := Modes.records tx.body i (inputCount tx.body method.toUInt32)
    method hash signature size
  ∃ call, CheckedTrace permissions s call ∧ Modes.Sending entry tx.body i method bytes call ∧
    CompactThrough bytes n (outputLink method) call fun counted =>
      Modes.Sending entry tx.body i method
        (Modes.outputs tx.body i 0 method hash signature size) counted ∧
      ∃ first, CheckedTrace permissions counted first ∧
        Modes.OutputRows tx.body i method hash signature size 0 n first fun out =>
          out.pc = coreRV64SignatureHashBase + 710 ∧
          Modes.Sending entry tx.body i method
            (Modes.outputs tx.body i n method hash signature size) out ∧ next out

/-- Both the empty and active output paths retain a paired path
from the original input prefix and its installed code. -/
theorem Outputs.paired (images : Loaded permissions Images s.mem)
    (run : Outputs tx i hash signature method size entry s P)
    (step : ∀ t, Paired s t → Loaded permissions Images t.mem → P t → Q t) :
    Outputs tx i hash signature method size entry s Q := by
  obtain ⟨call, first, live, count⟩ := run
  refine ⟨call, first, live, ?_⟩
  apply compact count
  rintro counted sent ⟨stream, start, path, rows⟩
  refine ⟨stream, start, path, ?_⟩
  apply outputRows rows
  rintro t loop ⟨pc, data, more⟩
  have beginPath := ((segment first).trans sent).trans (segment path)
  obtain ⟨kept, both⟩ := Path.paired images (beginPath.trans loop)
  exact ⟨pc, data, step t (both (by rw [pc]; decide)) kept more⟩

/-- The original count and each row admit a reply up to +710. -/
theorem Outputs.witness (run : Outputs tx i hash signature method size entry s P) :
    let n := outputCount tx.body i method.toUInt32
    ∃ out : State, out.pc = coreRV64SignatureHashBase + 710 ∧
      Modes.Sending entry tx.body i method
        (Modes.outputs tx.body i n method hash signature size) out ∧ P out := by
  obtain ⟨_, _, _, count⟩ := run
  obtain ⟨_, _, _, _, _, rows⟩ := count.witness
  exact Modes.OutputRows.witness rows

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.Outputs.paired
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.Outputs.witness

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer
