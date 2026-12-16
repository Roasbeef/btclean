import BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputSubmit
import BtcLean.Impl.ISA.X86.VerifyUnlockOutputFields
import BtcLean.Impl.ISA.X86.EvalRowModeBlank

/-!
  # Reading the effective output script

  The local zero marker and out-of-line source are distinguished
  by the same branch that supplied the amount.

  Checked claims:
  * The stored size yields a CompactSize submission for the effective script.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash hiding inputCount
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State}

open BtcLean.Impl.ISA.TokenizerImages
variable {pos : Nat} {counting : Bool}

variable {method : UInt8}

open BtcLean.Script.Sighash (anyoneCanPay isSingle isNone)
open Core.Legacy (inputCount inputSource selectedInput inputSource_selected inputSource_valid)
variable {work : Fin 5 → Memory} {x : TxIn}
variable {sig pub : Script.Token} {coins : List Coin} {b : BtcLean.Block}
open Core.Legacy (inputPrefix selectedInput_valid)

variable {choices : Nat → Fin 5 → Memory} {size : hash.length = 20} {finish : State}

open Eval.RowWriter
variable {blank : Bool}

/-- The effective script is empty for a substitution and original otherwise. -/
def rowScriptBytes (blank : Bool) (x : TxOut) : List UInt8 :=
  if blank then [] else x.scriptPubKey.code.val

/-- The original row carries an external size and pointer backed by
the script payload of the same transaction. -/
theorem ModeRowLive.script (h : ModeRowLive method false body i coin j bytes s) :
    let script := (body.outputs.val[j]'h.active).scriptPubKey.code.val
    readLE s.mem (s.regs 3 + 28) 4 = word (script.length + 29) ∧
    readLE s.mem (s.regs 3) 8 = rowScript body j ∧ script.length ≤ 2 ^ 20 ∧
    Core.ScriptRange s.mem (rowScript body j) (rowScript body j + word script.length) script := by
  obtain ⟨fields, data⟩ := h.source.fields.2.output j h.active
  have ext := fields.storage (Core.Legacy.outputBounds h.source.limits h.active).2.2
  rw [h.args.1]
  exact ⟨ext.1, ext.2, le_trans (List.le_sum_of_mem
    (List.mem_map.mpr ⟨_, List.getElem_mem h.active, rfl⟩)) h.source.limits.locking, data⟩

/-- The substituted output has inline size zero. -/
theorem ModeRowLive.empty (h : ModeRowLive method true body i coin j bytes s) :
    readLE s.mem (s.regs 3 + 28) 4 = 0 := by
  rw [h.args.1, show rowArg true j + 28 = hashSP + 548 from rfl]
  exact h.marker rfl

/-- The current size field is readable on either path. -/
theorem ModeRowLive.readSize (h : ModeRowLive method blank body i coin j bytes s) :
    UserSpan permissions.readable (s.regs 3 + 28) 4 := by
  rw [h.args.1]
  cases blank
  · change UserSpan _ (rowAddress j + 8 + 28) 4
    rw [BitVec.add_assoc]
    exact (rowReadable (h.active.trans_le h.source.limits.outputs)).field 36 4 (by decide)
  change UserSpan _ (hashSP + 548) 4
  exact readable (by decide)

/-- The measured size selects either zero or the original script length
for the CompactSize call, preserving the actual caller. -/
theorem ModeRowLive.length (h : ModeRowLive method blank body i coin j bytes s)
    (pc : s.pc = coreAMD64OutputWriterBase + 45)
    (fits : bytes.length + 5 < 2 ^ 64) (first second : Memory) :
    let n := (rowScriptBytes blank (body.outputs.val[j]'h.active)).length
    ∃ out, RowLength s out n bytes first second ∧
      out.pc = coreAMD64OutputWriterBase + 66 ∧ RowFrame s.mem out.mem ∧
      ModeRowLive method blank body i coin j
        (bytes ++ CompactSize.encode (UInt64.ofNat n)) out := by
  intro n
  obtain ⟨code, ex⟩ := h.source.images.1
  have bound : n ≤ 2 ^ 20 := by
    cases blank
    · exact h.script.2.2.1
    exact Nat.zero_le _
  have result : CheckedArrives permissions ⟨coreAMD64OutputWriterBase + 45, s.regs,
      s.flags, s.mem, s.fsBase⟩ (AtCall s.mem rowSP s.fsBase s.regs
        (coreAMD64OutputWriterBase + -6437808) (coreAMD64OutputWriterBase + 66)
        (word n) (s.regs 2)) := by
    cases blank
    · exact lengthCall code ex h.kept.1 h.script.1 h.script.2.2.1 h.readSize
        (writable (by decide) (by decide)) (by decide)
    exact blankLength code ex h.kept.1 h.empty h.readSize
      (writable (by decide) (by decide)) (by decide)
  obtain ⟨_, call, path, step⟩ := result
  rw [← pc] at path
  obtain ⟨push, prior, slot⟩ := h.push step
  have entry : CompactEntry call n bytes true := by
    obtain ⟨site, fs, _, top, writer, arg, _⟩ := step
    obtain ⟨_, _, _, _, _, tls, df⟩ := h.kept
    refine ⟨(h.source.after push.outer).writers, site, ⟨top, ?_⟩,
      ⟨fs.trans tls, path.direction.trans df⟩, ⟨writer.trans h.args.2, arg⟩,
      ⟨bound, ?_⟩, prior⟩
    · change (readLE call.mem rowLink 8).toNat < 2 ^ 47
      rw [slot]
      decide
    split <;> omega
  obtain ⟨out, run⟩ := entry.run first second
  obtain ⟨_, done⟩ := run.exit
  have frame := RowFrame.compact done.frame
  exact ⟨out, ⟨call, path, slot, run⟩, done.caller.1.trans slot, push.trans frame,
    h.after step frame done.kept done.caller.2 done.thread done.data⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
