import BtcLean.Impl.ISA.X86.VerifyUnlockModeEmpty
import BtcLean.Impl.ISA.X86.VerifyUnlockModeRecord

/-!
  # Sequence choice after a nonselected outpoint

  The caller chooses the empty-script arm and tests the retained mode.
  The length call uses the measured zero local.

  Checked claims:
  * The resulting cursor and sequence site retain the original row.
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

/-- The nonselected branch omits a script payload and tests the original mode. -/
def ModeEmpty (method : UInt8) (s out : State) (j : Nat) (bytes : List UInt8)
    (scratch : Memory) : Prop :=
  ∃ arm call back, CheckedTrace permissions s arm ∧ arm.pc = coreAMD64SignatureHashBase + 720 ∧
    InputFrame s.mem arm.mem ∧
    InputLength arm call back (coreAMD64SignatureHashBase + 750) 0 bytes scratch scratch ∧
    back.pc = coreAMD64SignatureHashBase + 750 ∧ readLE back.mem (hashSP + 540) 4 = 0 ∧
    CheckedTrace permissions back out ∧ out.mem = back.mem ∧
    out.pc = coreAMD64SignatureHashBase + (if clearSequence method then 798 else 903) ∧
    readLE out.mem (hashSP + 16) 8 = word (104 * j)

/-- The script choice, zero length call and mode test preserve the protected inputs. -/
theorem ModeEmpty.frame
    (h : ModeEmpty method s out j bytes scratch) : InputFrame s.mem out.mem := by
  obtain ⟨_, _, _, _, _, prior, length, _, _, _, mem, _⟩ := h
  rw [mem]
  exact prior.trans length.frame

/-- The retained original offset and the checked mode-dependent site
supply either the sequence load or the zero-sequence write. -/
theorem ModeEmpty.site (h : ModeEmpty method s out j bytes scratch) :
    out.pc = coreAMD64SignatureHashBase + (if clearSequence method then 798 else 903) ∧
    readLE out.mem (hashSP + 16) 8 = word (104 * j) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, result⟩ := h
  exact result

/-- An active index distinct from the signing index contributes
exactly the empty script byte before the checked sequence decision. -/
theorem ModeCursor.writeEmpty
    (h : ModeCursor method body i coin hash signature j bytes s)
    (pc : s.pc = coreAMD64SignatureHashBase + pointReturn method)
    (offset : PointOffset method i j s)
    (active : j < inputCount body method.toUInt32)
    (full : ¬anyoneCanPay method.toUInt32) (other : j ≠ selectedInput i method.toUInt32)
    (fits : bytes.length + 3 < 2 ^ 64) (scratch : Memory) :
    ∃ out, ModeEmpty method s out j bytes scratch ∧
      ModeCursor method body i coin hash signature j (bytes ++ [0]) out := by
  obtain ⟨arm, select, dst, frame, pos, cursor⟩ := h.choose pc offset active
  rw [ite_eq_right other] at dst
  rw [inputSource, ite_eq_right full] at pos
  obtain ⟨call, back, run, link, len, slot, live⟩ := cursor.emptyLength dst pos fits scratch
  obtain ⟨sp, arg, idx, script, ctx, fs, df⟩ := live.regs
  obtain ⟨_, out, path, site, tls, mem, rsp, txPtr, r14, bx, r13⟩ :=
    skipArm (f := back.flags) (fs := back.fsBase) live.source.text.1 live.source.text.2
      sp len live.flags.2.1 (readable (by decide))
  rw [← link] at path
  have trace : CheckedTrace permissions back out := path
  exact ⟨out, ⟨arm, call, back, select, dst, frame, run, link, len, trace, mem, site,
      by rw [mem, slot]⟩, live.same mem ⟨rsp, txPtr.trans arg, r14.trans idx,
      bx.trans script, r13.trans ctx, tls.trans fs, trace.direction.trans df⟩⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
