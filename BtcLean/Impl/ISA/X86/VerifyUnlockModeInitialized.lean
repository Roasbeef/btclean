import BtcLean.Impl.ISA.X86.VerifyUnlockModeFrame
import BtcLean.Impl.ISA.X86.VerifyUnlockShaInitial

/-!
  # Initializing the x86-64 regular signing receiver

  The regular legacy path executes the existing linked
  constructor on its own stack context. The return is to
  SignatureHash +230 with the transaction pointer in R15.

  Checked claims:
  * The initial chaining words and byte count come from the linked constructor.
  * The selected input, transaction and processed script survive its RET.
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

/-- The ordinary writer has executed the constructor and guard check
and returned with the initial eight SHA-256 words and a zero count. -/
structure ModeInitialized (method : UInt8) (d ctor back : State) : Prop where
  /-- The constructor entry is the actual linked call. -/
  start : ModeCtor method d ctor
  /-- The checked constructor returns directly to SignatureHash. -/
  ret : Returns permissions ctor (· = back)
  /-- The version copy begins at this return address. -/
  pc : back.pc = coreAMD64SignatureHashBase + 230
  /-- RSP is restored. -/
  top : back.regs 4 = hashSP
  /-- The receiver and method mask are retained. -/
  receiver : back.regs 13 = writerContext ∧ back.regs 5 = payMask method
  /-- The script, index and transaction pointer survive the constructor. -/
  kept : back.regs 3 = d.regs 3 ∧ back.regs 14 = d.regs 14 ∧ back.regs 15 = d.regs 15
  /-- The thread base and direction bit are unchanged. -/
  thread : back.fsBase = 0x6000 ∧ back.directionFlag = false
  /-- The constructor updated only its context and guard slot. -/
  mem : back.mem = Eval.Hash.initialized ctor.mem writerContext writerLow 0x6028
  /-- The live receiver is ready for its first write. -/
  init : Core.Sha.Initial back.mem writerContext

/-- The ordinary constructor executes on the same selected transaction
and script. Its actual return reaches the version copy. -/
theorem LegacyDecision.initializeMode
    (h : LegacyDecision tx i coin hash signature key ptr address array method v u t d)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    ∃ ctor back, ModeInitialized method d ctor back := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨ctor, started⟩ := h.modeCtor regular
  have source := (h.memory size bound).source
  obtain ⟨text, ex⟩ := (source.writerCode size).1
  have mapped := Eval.preserve started.path text ex
  have iv := started.frame.mapped
    (separate (by decide) (by decide) (by decide)) (source.writerIV size)
  have pc : ctor.pc = coreAMD64Sha256CtorBase + 0 := started.pc
  have run := Eval.Hash.returns_ctor (r := ctor.regs) (f := ctor.flags) (fs := ctor.fsBase)
    (ret := coreAMD64SignatureHashBase + 230) mapped ex started.top started.receiver.1 iv
    (readable (by decide)) (writable (by decide) (by decide))
    (writable (by decide) (by decide)) (readable (by decide)) (readable (by decide))
    (by rw [started.thread.1]; exact readable (by decide)) started.locals.1 (by decide)
    (separate (by decide) (by decide) (by decide))
    (by rw [started.thread.1]; exact separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))
    (by rw [started.thread.1]; exact separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))
  rw [← pc] at run
  obtain ⟨before, back, path, ret, step, link, tls, rsp, bp, script, _, obj, idx, body, df,
    mem⟩ := run
  rw [started.thread.1] at mem
  refine ⟨ctor, back, started, ⟨before, back, path, ret, step, rfl⟩, link, rsp,
    ⟨obj.trans started.receiver.2, bp.trans started.mask⟩, ⟨script.trans started.kept.1,
      idx.trans started.kept.2.1, body.trans started.kept.2.2⟩,
    ⟨tls.trans started.thread.1, ?_⟩, mem, ?_⟩
  · unfold State.directionFlag dfSlot
    rw [df]
    exact started.thread.2
  rw [mem]
  exact (Eval.Hash.initialAt ..).shared

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
