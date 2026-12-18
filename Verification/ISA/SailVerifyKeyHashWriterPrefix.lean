import SailVerifyKeyHashWriterInputs
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeHashCaller

/-!
  # The paired version, count and input prefix

  Checked claims:
  * All effective input paths start at the original hash entry
    and retain all services through the output decision at +690.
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

open Core.Legacy (inputCount caller)
open BtcLean.Serialize
open LegacyWriter.Modes (Cursor records HashCaller InputsThrough HashThrough)

variable {bytes chunk hash signature : List UInt8} {s t u v w a b entry : State}
  {method : UInt8} {i j n : Nat} {ret : Word} {P Q : State → Prop}
  {body : TxBody} {tx : Tx} {input : TxIn} {coin : Coin} {token key : Script.Token}
  {size : hash.length = 20} {verdict : Bool} {ptr address array : Word}
  {next : State → State → Prop}

/-- Starting from the reached hash entry, the actual version
and count calls precede the measured effective input rows.
Every permitted response ends at the output count decision. -/
def Prefix (tx : Tx) (i : Nat) (hash signature : List UInt8) (method : UInt8)
    (size : hash.length = 20) (entry : State) (next : State → Prop) : Prop :=
  let n := inputCount tx.body method.toUInt32
  VersionPath tx i hash signature method entry fun s =>
    ∃ call, CountSite tx.body i method entry s call ∧
      CompactThrough (Codec.encode tx.body.version) n (countLink method) call fun back =>
        ∃ out, CheckedTrace permissions back out ∧ AtInputs tx.body i method entry out ∧
          ∃ start, CheckedTrace permissions out start ∧
            start.pc = coreRV64SignatureHashBase + 312 ∧
            Rows tx.body i method hash signature size 0 n start fun t =>
              t.pc = coreRV64SignatureHashBase + 690 ∧
              Cursor entry tx.body i n method (records tx.body i n method hash signature size) t ∧
              next t

/-- Every version reply follows the same checked constructor call
and the actual write of the four bytes at the selected receiver. -/
theorem version (run : VersionPath tx i hash signature method entry P)
    (step : ∀ t, Path entry t → P t → Q t) :
    VersionPath tx i hash signature method entry Q := by
  obtain ⟨a, b, choice, ctor, req, data, existsReply, after⟩ := run
  refine ⟨a, b, choice, ctor, req, data, existsReply, ?_⟩
  obtain ⟨_, _, initial, _, initPath, _, toWrite⟩ := ctor.path
  have trace := ((choice.path.trans initial).trans initPath).trans toWrite
  intro t reply
  obtain ⟨count, more⟩ := after t reply
  exact ⟨count, step t (send trace req reply) more⟩

/-- A prefix continuation may use the paired client and every
retained image at the original output count decision. -/
theorem Prefix.paired (images : Loaded permissions Images entry.mem)
    (run : Prefix tx i hash signature method size entry P)
    (step : ∀ t, Paired entry t → Loaded permissions Images t.mem → P t → Q t) :
    Prefix tx i hash signature method size entry Q := by
  apply version run
  rintro s beginPath ⟨call, site, prefixRun⟩
  refine ⟨call, site, ?_⟩
  apply compact prefixRun
  rintro back count ⟨out, setup, atInputs, start, advance, pc, rows⟩
  refine ⟨out, setup, atInputs, start, advance, pc, ?_⟩
  apply inputs rows
  rintro t bodyPath ⟨test, cursor, more⟩
  have sent := (beginPath.trans (segment site.path)).trans count
  have tail := (segment (setup.trans advance)).trans bodyPath
  obtain ⟨kept, path⟩ := Path.paired images (sent.trans tail)
  exact ⟨test, cursor, step t (path (by rw [test]; decide)) kept more⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.version
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.Prefix.paired

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer
