import BtcLean.Impl.ISA.X86.EvalLegacyInputSkip
import BtcLean.Impl.ISA.X86.VerifyUnlockInputChoice
import BtcLean.Impl.ISA.X86.VerifyUnlockInputEmpty

/-!
  # The unselected input's script

  The same applied cursor controls the comparison, the compact
  length and the decision to skip the payload.

  Checked claims:
  * A different input contributes exactly one zero script byte
    and reaches the original sequence load with its offset intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State}

/-- The checked comparison takes the unselected arm, the length
writer emits zero, and the linked size test skips the payload. -/
structure EmptyScriptPath (s out : State) (j : Nat) (bytes : List UInt8)
    (scratch : Memory) : Prop where
  /-- The measured length write starts and ends inside this script arm. -/
  path : ∃ arm call back, CheckedTrace permissions s arm ∧
    arm.pc = coreAMD64SignatureHashBase + 720 ∧ arm.mem = s.mem ∧
    InputLength arm call back (coreAMD64SignatureHashBase + 750) 0 bytes scratch scratch ∧
    back.pc = coreAMD64SignatureHashBase + 750 ∧ readLE back.mem (hashSP + 540) 4 = 0 ∧
    CheckedTrace permissions back out ∧ out.mem = back.mem
  /-- The next instruction reloads the active record for the sequence. -/
  pc : out.pc = coreAMD64SignatureHashBase + 903
  /-- The original active record offset is still available for that load. -/
  offset : readLE out.mem (hashSP + 16) 8 = word (104 * j)

/-- An active index distinct from the signing index yields the single
empty script byte, followed by the unmodified sequence path. -/
theorem InputCursor.writeEmpty (h : InputCursor body i coin hash signature j bytes s)
    (pc : s.pc = coreAMD64SignatureHashBase + 709)
    (offset : readLE s.mem (hashSP + 16) 8 = word (104 * j))
    (active : j < body.inputs.val.length) (other : i ≠ j)
    (fits : bytes.length + 3 < 2 ^ 64) (scratch : Memory) :
    ∃ out, EmptyScriptPath s out j bytes scratch ∧
      InputCursor body i coin hash signature j (bytes ++ [0]) out := by
  obtain ⟨arm, select, dst, unchanged, pos, cursor⟩ := h.choose pc offset active
  rw [ite_eq_right other] at dst
  obtain ⟨call, back, run, link, len, slot, live⟩ := cursor.emptyLength dst pos fits scratch
  obtain ⟨sp, arg, idx, script, ctx, fs, df⟩ := live.regs
  obtain ⟨_, out, path, site, tls, mem, rsp, txPtr, r14, bx, r13⟩ :=
    skipScript (f := back.flags) (fs := back.fsBase) live.source.text.1 live.source.text.2
      sp len live.flags.2.1 (readable (by decide))
  rw [← link] at path
  have trace : CheckedTrace permissions back out := path
  exact ⟨out, ⟨⟨arm, call, back, select, dst, unchanged, run, link, len, trace, mem⟩,
    site, by rw [mem, slot]⟩, live.same mem ⟨rsp, txPtr.trans arg, r14.trans idx,
      bx.trans script, r13.trans ctx, tls.trans fs, trace.direction.trans df⟩⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
