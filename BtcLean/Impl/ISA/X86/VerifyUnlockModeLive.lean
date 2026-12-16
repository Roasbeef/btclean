import BtcLean.Impl.ISA.X86.VerifyUnlockModeData

/-!
  # What the ordinary x86-64 writer preserves

  The service may change its entire private region below the
  version link. The saved registers, guard, checker, active script
  and original shortened signature all lie outside this region.

  Checked claims:
  * The guard and six callee saves retain the original words.
  * The script storage and shortened signature retain the selected bytes.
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
  {method : UInt8}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}

open Core.SequencePool (payload)

variable {scratch : Memory}

/-- The guard, six saved words and return link are above the receiver.
The loaded guard still agrees with the thread's own guard. -/
theorem ModeWritten.saved
    (h : ModeWritten method tx i coin hash signature key ptr address array v u t d ctor
      back call scratch out) :
    readLE out.mem (hashSP + 728) 8 = readLE out.mem (out.fsBase + 40) 8 ∧
    readLE out.mem (hashSP + 744) 8 = t.regs 3 ∧
    readLE out.mem (hashSP + 752) 8 = t.regs 5 ∧
    readLE out.mem (hashSP + 760) 8 = t.regs 12 ∧
    readLE out.mem (hashSP + 768) 8 = t.regs 13 ∧
    readLE out.mem (hashSP + 776) 8 = t.regs 14 ∧
    readLE out.mem (hashSP + 784) 8 = t.regs 15 ∧
    readLE out.mem (hashSP + 792) 8 = readLE t.mem (hashSP + 792) 8 := by
  obtain ⟨_, _, _, _, _, _, _, tls, _⟩ := h.decision.arguments
  have thread := h.decision.choice.tls.symm.trans tls
  obtain ⟨bx, bp, s12, s13, s14, s15⟩ := h.decision.choice.saves
  have frame := h.frame
  have above : DisjointRead (scratchAt writerLink) 4832 (hashSP + 728) 72 :=
    separate (by decide) (by decide) (by decide)
  have field (j : Nat) (fit : j + 8 ≤ 72) :=
    frame _ _ (above.field j 8 fit)
  refine ⟨?_, (field 16 (by decide)).trans bx, (field 24 (by decide)).trans bp,
    (field 32 (by decide)).trans s12, (field 40 (by decide)).trans s13,
    (field 48 (by decide)).trans s14, (field 56 (by decide)).trans s15,
    (field 64 (by decide)).trans (h.decision.choice.frame _ _
      (separate (by decide) (by decide) (by decide)))⟩
  have current := h.decision.choice.slots.2.2.2.2
  rw [thread] at current
  rw [h.writer.thread.1, frame _ 8 (separate (by decide) (by decide) (by decide)), current,
    frame _ 8 (separate (by decide) (by decide) (by decide)),
    h.decision.choice.frame _ 8 (separate (by decide) (by decide) (by decide))]

/-- The live script object and the checker's shortened signature
remain available for the rest of the ordinary signing path. -/
theorem ModeWritten.operands
    (h : ModeWritten method tx i coin hash signature key ptr address array v u t d ctor
      back call scratch out) (size : hash.length = 20) (bound : signature.length ≤ 520) :
    Core.Storage out.mem scriptCode scriptCode (Spend.keyHashCode hash signature).length ∧
    Core.ScriptRange out.mem scriptCode
      (scriptCode + word (Spend.keyHashCode hash signature).length)
      (Spend.keyHashCode hash signature) ∧
    Core.Output.Holds out.mem (checkerSP + 16) (payload 4)
      (payload 4 + word signature.length) signature.dropLast := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨storage, script⟩ := (h.decision.memory size bound).legacyScript size
  have item := h.decision.shorter bound
  have frame : Scan.Framed d.mem out.mem (scratchAt writerLink) 4832 := h.frame
  have code : DisjointRead (scratchAt writerLink) 4832 scriptCode 32 :=
    separate (by decide) (by decide) (by decide)
  have header : DisjointRead (scratchAt writerLink) 4832 (checkerSP + 16) 24 :=
    separate (by decide) (by decide) (by decide)
  have bytes : DisjointRead (scratchAt writerLink) 4832 (payload 4) 520 :=
    separate (by decide) (by decide) (by decide)
  refine ⟨?_, ?_, item.1.after (fun j hj => frame _ _ (header.field j _ hj)), ?_⟩
  · unfold Core.Storage
    rw [frame (scriptCode + 28) 4 (code.field 28 4 (by decide)),
      frame scriptCode 8 (separate (by decide) (by decide) (by decide))]
    exact storage
  · apply script.after
    intro j hj
    rw [Spend.keyHashCode_length size] at hj
    exact frame.byte code (by split at hj <;> omega)
  intro j hj
  exact (frame.byte bytes (show j < 520 by rw [List.length_dropLast] at hj; omega)).trans
    (item.2 j hj)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
