import BtcLean.Impl.ISA.X86.VerifyUnlockOutputPosition

/-!
  # Arguments to the linked output writer

  Both comparison branches read the original transaction. The saved
  signing index can differ from the current output row.

  Checked claims:
  * An in-range row has a readable amount and embedded script object.
  * The actual output call uses the same row for both fields and pushes the +2089 link.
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

open Core.Legacy (OutputAt)

/-- Address of the output's amount at its 40-byte stride. -/
def rowAddress (j : Nat) : Word := Core.Legacy.entry 0x2900000 40 j

/-- Address of the first byte in the selected output's external script buffer. -/
def rowScript (body : TxBody) (j : Nat) : Word :=
  Core.Legacy.dataAt 0x3000000 (Core.Legacy.locking body) j

/-- The entire active row lies inside the readable transaction range. -/
theorem rowReadable (bound : j < 2 ^ 17) :
    UserSpan permissions.readable (rowAddress j) 40 := by
  apply readable
  rw [rowAddress, Core.Legacy.outputAddress bound]
  omega

/-- The actual output helper receives the original amount by value and
the address of the script object immediately following it. -/
def OutputCall (s call : State) (j n : Nat) : Prop :=
  CheckedTrace permissions s call ∧ call.pc = coreAMD64OutputWriterBase ∧
    call.mem = storeLE 8 s.mem writerLink (coreAMD64SignatureHashBase + 2089) ∧
    call.regs 4 = writerLink ∧ call.regs 7 = writerContext ∧
    call.regs 6 = readLE s.mem (rowAddress j) 8 ∧ call.regs 2 = rowAddress j + 8 ∧
    RowRegs call j ∧ call.regs 12 = word n ∧ call.regs 13 = writerContext ∧
    call.regs 15 = transaction ∧ call.fsBase = 0x6000 ∧ call.directionFlag = false

/-- An active iteration checks the original output selection, reads its
amount and reaches the writer with its true caller link. -/
theorem OutputPosition.enter (h : OutputPosition body i coin hash signature size j s)
    (active : j < body.outputs.val.length) :
    ∃ call, OutputCall s call j body.outputs.val.length := by
  have src := h.live.source
  have loc := h.place
  rw [ite_eq_right active.ne] at loc
  obtain ⟨pc, bx, bp, flag⟩ := loc
  obtain ⟨sp, txPtr, ctx, count, fs, df⟩ := h.live.regs
  obtain ⟨code, ex⟩ := src.text
  obtain ⟨_, t, path, site, mem, regs, tls⟩ := outputChoice (f := s.flags) (fs := s.fsBase)
    code ex sp flag (readable (by decide))
  rw [← pc] at path
  have row : readLE t.mem (transaction + 24) 8 + t.regs 5 = rowAddress j := by
    rw [mem, regs, bp, src.fields.2.outputStart]
    rfl
  have read : UserSpan permissions.readable (rowAddress j) 8 := by
    simpa using (rowReadable (active.trans_le src.limits.outputs)).field 0 8 (by decide)
  obtain ⟨_, call, jump, dest, thread, heap, top, obj, amount, script, idx, off,
      total, writer, f, tx⟩ :=
    outputCall (f := t.flags) (fs := t.fsBase) (Eval.preserve path code ex) ex
      (by rw [regs, sp]) (by rw [regs, txPtr]) row (readable (by decide)) read
      (writable (by decide) (by decide)) (by decide)
  rw [← site] at jump
  rw [regs] at obj idx off total writer f
  rw [mem] at heap amount
  exact ⟨call, path.trans jump, dest, heap, top, obj.trans ctx, amount, script,
    ⟨idx.trans bx, off.trans bp, by rw [f, flag]⟩, total.trans count, writer.trans ctx,
    tx, thread.trans (tls.trans fs), jump.direction.trans (path.direction.trans df)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
