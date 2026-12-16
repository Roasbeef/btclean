import BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputPosition
import BtcLean.Impl.ISA.X86.EvalLegacyModeBlank
import BtcLean.Impl.ISA.X86.VerifyUnlockOutputCall

/-!
  # The measured output argument pair

  Both original and blank rows call the same helper. The caller
  retains its own row, count and mode under both links.

  Checked claims:
  * Each active position selects one checked call and its real link.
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

/-- SINGLE positions before the selected input use the local object. -/
def substitutes (method : UInt8) (i j : Nat) : Bool :=
  decide (isSingle method.toUInt32 ∧ j < i)

/-- The local and original objects have distinct continuations. -/
def rowResume (blank : Bool) : Word := if blank then 2031 else 2089

/-- Only the substitute initializes a new script object. -/
def rowHeap (blank : Bool) (m : Memory) : Memory :=
  if blank then blankObject m hashSP else m

/-- The writer receives the appropriate inline or external script object. -/
def rowArg (blank : Bool) (j : Nat) : Word :=
  if blank then hashSP + 520 else rowAddress j + 8

/-- The received amount is the all-ones word or the live output field. -/
def rowAmount (blank : Bool) (m : Memory) (j : Nat) : Word :=
  if blank then -1 else readLE m (rowAddress j) 8

/-- The reached writer call has a measured amount, script, caller
and register state at the requested output index. -/
def ModeRowCall (method : UInt8) (blank : Bool) (s call : State) (j n : Nat) : Prop :=
  CheckedTrace permissions s call ∧ call.pc = coreAMD64OutputWriterBase ∧
    call.mem = storeLE 8 (rowHeap blank s.mem) writerLink
      (coreAMD64SignatureHashBase + rowResume blank) ∧
    call.regs 4 = writerLink ∧ call.regs 7 = writerContext ∧
    call.regs 6 = rowAmount blank s.mem j ∧ call.regs 2 = rowArg blank j ∧
    ModeRowRegs method call j ∧ call.regs 12 = word n ∧ call.regs 13 = writerContext ∧
    call.regs 15 = transaction ∧ call.fsBase = 0x6000 ∧ call.directionFlag = false

/-- Every live position selects the original row except earlier
SINGLE rows, which enter the helper with the local blank object. -/
theorem ModeOutputPosition.enter
    (h : ModeOutputPosition method body i coin hash signature size j s)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (active : j < Core.Legacy.outputCount body i method.toUInt32) :
    ∃ call, ModeRowCall method (substitutes method i j) s call j
      (Core.Legacy.outputCount body i method.toUInt32) := by
  have src := h.live.source
  have loc := h.place
  rw [ite_eq_right active.ne] at loc
  obtain ⟨pc, bx, bp, flag⟩ := loc
  obtain ⟨sp, txPtr, ctx, count, fs, df⟩ := h.live.regs
  obtain ⟨code, ex⟩ := src.text
  have no : ¬isNone method.toUInt32 := by
    intro yes
    rw [Core.Legacy.outputCount, ite_eq_left yes] at active
    exact Nat.not_lt_zero _ active
  have limit : isSingle method.toUInt32 → j ≤ i := by
    intro one
    rw [Core.Legacy.outputCount, ite_eq_right no, ite_eq_left one] at active
    omega
  have bound := (src.valid.trans_le src.limits.inputs).le.trans (by decide : 2 ^ 15 ≤ 2 ^ 17)
  obtain ⟨_, t, path, site, mem, regs, tls⟩ := modeOutputChoice (f := s.flags) (fs := s.fsBase)
    code ex sp flag (readable (by decide)) src.flags.1 bx bound limit
  rw [← pc] at path
  by_cases blank : isSingle method.toUInt32 ∧ j < i
  · rw [ite_eq_left blank] at site
    obtain ⟨_, call, jump, dest, thread, heap, top, obj, amount, script, idx, off,
        total, writer, f, tx⟩ :=
      blankOutputCall (r := t.regs) (sp := hashSP) (f := t.flags) (fs := t.fsBase)
        (Eval.preserve path code ex) ex
        (by rw [regs, sp]) (writable (by decide) (by decide))
        (writable (by decide) (by decide)) (by decide)
    rw [← site] at jump
    rw [regs] at obj idx off total writer f tx
    rw [mem] at heap
    rw [substitutes, decide_eq_true blank]
    exact ⟨call, path.trans jump, dest, heap, top, obj.trans ctx, amount, script,
      ⟨idx.trans bx, off.trans bp, by rw [f, flag]⟩, total.trans (count no), writer.trans ctx,
      tx.trans txPtr, thread.trans (tls.trans fs), jump.direction.trans (path.direction.trans df)⟩
  rw [ite_eq_right blank] at site
  rw [substitutes, decide_eq_false blank]
  have row : readLE t.mem (transaction + 24) 8 + t.regs 5 = rowAddress j := by
    rw [mem, regs, bp, src.fields.2.outputStart]
    rfl
  have read : UserSpan permissions.readable (rowAddress j) 8 := by
    simpa using (rowReadable (active.trans_le
      ((Core.Legacy.outputCount_valid regular).trans src.limits.outputs))).field 0 8 (by decide)
  obtain ⟨_, call, jump, dest, thread, heap, top, obj, amount, script, idx, off,
      total, writer, f, tx⟩ :=
    outputCall (f := t.flags) (fs := t.fsBase) (Eval.preserve path code ex) ex
      (by rw [regs, sp]) (by rw [regs, txPtr]) row (readable (by decide)) read
      (writable (by decide) (by decide)) (by decide)
  rw [← site] at jump
  rw [regs] at obj idx off total writer f
  rw [mem] at heap amount
  exact ⟨call, path.trans jump, dest, heap, top, obj.trans ctx, amount, script,
    ⟨idx.trans bx, off.trans bp, by rw [f, flag]⟩, total.trans (count no), writer.trans ctx,
    tx, thread.trans (tls.trans fs), jump.direction.trans (path.direction.trans df)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
