import BtcLean.Impl.ISA.X86.EvalLegacyOutputNext
import BtcLean.Impl.ISA.X86.EvalRowWriterLeave
import BtcLean.Impl.ISA.X86.EvalRowWriterData
import BtcLean.Impl.ISA.X86.VerifyUnlockOutputCount

/-!
  # Output loop initialization

  The return from the count call supplies R12D even for zero outputs.
  Only the nonempty arm prepares a row index and displacement.

  Checked claims:
  * The measured count test either reaches the lock time or initializes row zero.
  * The checked setup leaves memory and the buffered prefix unchanged.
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

variable {body : TxBody} {mid : State} {work : Nat → Fin 4 → Memory} {extra : Memory}

variable {size : hash.length = 20}

open Eval.RowWriter

/-- The byte offset, index and zero SINGLE flag for one live loop iteration. -/
def RowRegs (s : State) (j : Nat) : Prop :=
  s.regs 3 = word j ∧ s.regs 5 = word (40 * j) ∧ (s.regs 14).truncate 8 = 0

/-- The output loop is either finished or ready for the next actual row. -/
structure OutputPosition (body : TxBody) (i : Nat) (coin : Coin) (hash signature : List UInt8)
    (size : hash.length = 20) (j : Nat) (s : State) : Prop where
  /-- The receiver contains precisely the bytes before the next row. -/
  live : OutputCursor body i coin hash signature size j s
  /-- Only the continuing branch needs the two loop counters. -/
  place : if j = body.outputs.val.length then s.pc = coreAMD64SignatureHashBase + 981
    else s.pc = coreAMD64SignatureHashBase + 2061 ∧ RowRegs s j

/-- The checked count test skips an empty vector and enters the loop
with zeroed counters otherwise. In either case the receiver is unchanged. -/
theorem OutputCount.position
    (h : OutputCount body i coin hash signature size start s first second) :
    ∃ y, CheckedTrace permissions s y ∧ y.mem = s.mem ∧
      OutputPosition body i coin hash signature size 0 y := by
  have src := h.live.source
  obtain ⟨code, ex⟩ := src.text
  obtain ⟨sp, txPtr, receiver, count, fs, df⟩ := h.live.regs
  obtain ⟨_, t, path, pc, mem, regs, tls⟩ :=
    outputTest (f := s.flags) (fs := s.fsBase) code ex count src.limits.outputs
  rw [← h.pc] at path
  by_cases empty : body.outputs.val.length = 0
  · rw [ite_eq_left empty] at pc
    refine ⟨t, path, mem, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [mem]
      exact src
    · exact ⟨by rw [regs, sp], by rw [regs, txPtr], by rw [regs, receiver],
        by rw [regs, count], tls.trans fs, path.direction.trans df⟩
    · rw [mem]
      exact h.live.stream
    rw [ite_eq_left empty.symm]
    exact pc
  rw [ite_eq_right empty] at pc
  obtain ⟨_, y, init, site, heap, thread, top, tx', ctx, n, flag, index, offset⟩ :=
    outputStart (r := t.regs) (f := t.flags) (fs := t.fsBase)
      (Eval.preserve path code ex) ex (by rw [regs, sp])
      (by rw [mem]; exact src.flags.2.2.2.2.2) (readable (by decide))
  rw [← pc] at init
  rw [regs] at tx' ctx n
  have same := heap.trans mem
  refine ⟨y, path.trans init, same, ⟨?_, ⟨top, tx'.trans txPtr, ctx.trans receiver,
    n.trans count, thread.trans (tls.trans fs),
      init.direction.trans (path.direction.trans df)⟩, ?_⟩, ?_⟩
  · rw [same]
    exact src
  · rw [same]
    exact h.live.stream
  rw [ite_eq_right (Ne.symm empty)]
  exact ⟨site, index, offset, flag⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
