import BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputCount
import BtcLean.Impl.ISA.X86.EvalLegacyModeOutputChoice

/-!
  # The effective output loop entry

  The NONE continuation already names lock time. All other modes
  test the preserved count before touching the first output.

  Checked claims:
  * Zero effective outputs reach lock time without reading an output.
  * Positive counts enter the loop with the actual SINGLE flag.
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

/-- The current output position keeps its index, byte displacement
and SINGLE flag in the measured registers. -/
def ModeRowRegs (method : UInt8) (s : State) (j : Nat) : Prop :=
  s.regs 3 = word j ∧ s.regs 5 = word (40 * j) ∧ (s.regs 14).truncate 8 = singleFlag method

/-- The effective output cursor is at the next row or at lock time. -/
structure ModeOutputPosition (method : UInt8) (body : TxBody) (i : Nat) (coin : Coin)
    (hash signature : List UInt8) (size : hash.length = 20) (j : Nat) (s : State) : Prop where
  /-- The SHA receiver and the source are live. -/
  live : ModeOutputCursor method body i coin hash signature size j s
  /-- Only active positions need the index registers. -/
  place : if j = Core.Legacy.outputCount body i method.toUInt32 then
    s.pc = coreAMD64SignatureHashBase + 981
    else s.pc = coreAMD64SignatureHashBase + 2061 ∧ ModeRowRegs method s j

/-- The actual count return either bypasses the outputs or starts
at index zero with the measured flag for this invocation. -/
theorem ModeOutputCount.position
    (h : ModeOutputCount method body i coin hash signature size start s first second)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i)) :
    ∃ y, CheckedTrace permissions s y ∧ y.mem = s.mem ∧
      ModeOutputPosition method body i coin hash signature size 0 y := by
  have src := h.live.source
  obtain ⟨code, ex⟩ := src.text
  obtain ⟨sp, txPtr, receiver, count, fs, df⟩ := h.live.regs
  have site := h.pc
  rw [outputResume] at site
  by_cases none : isNone method.toUInt32
  · rw [ite_eq_left none] at site
    refine ⟨s, .refl, rfl, h.live, ?_⟩
    rw [Core.Legacy.outputCount, ite_eq_left none, ite_eq_left rfl]
    exact site
  rw [ite_eq_right none] at site
  obtain ⟨_, t, path, pc, mem, regs, tls⟩ :=
    outputTest (f := s.flags) (fs := s.fsBase) code ex (count none)
      ((Core.Legacy.outputCount_valid regular).trans src.limits.outputs)
  rw [← site] at path
  by_cases empty : Core.Legacy.outputCount body i method.toUInt32 = 0
  · rw [ite_eq_left empty] at pc
    refine ⟨t, path, mem, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [mem]
      exact src
    · exact ⟨by rw [regs, sp], by rw [regs, txPtr], by rw [regs, receiver],
        fun yes => by rw [regs, count yes], tls.trans fs, path.direction.trans df⟩
    · rw [mem]
      exact h.live.stream
    rw [ite_eq_left empty.symm]
    exact pc
  rw [ite_eq_right empty] at pc
  obtain ⟨_, y, init, pos, heap, thread, top, tx', ctx, n, flag, index, offset⟩ :=
    modeOutputStart (r := t.regs) (f := t.flags) (fs := t.fsBase) (method := method)
      (Eval.preserve path code ex) ex (by rw [regs, sp])
      (by rw [mem]; exact src.flags.2.2.2.2.2) (readable (by decide))
  rw [← pc] at init
  rw [regs] at tx' ctx n
  have same := heap.trans mem
  refine ⟨y, path.trans init, same, ⟨?_, ⟨top, tx'.trans txPtr, ctx.trans receiver,
    fun yes => n.trans (count yes), thread.trans (tls.trans fs),
      init.direction.trans (path.direction.trans df)⟩, ?_⟩, ?_⟩
  · rw [same]
    exact src
  · rw [same]
    exact h.live.stream
  rw [ite_eq_right (Ne.symm empty)]
  exact ⟨pos, index, offset, flag⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
