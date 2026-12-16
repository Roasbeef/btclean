import BtcLean.Impl.ISA.X86.EvalLegacyVersionCall
import BtcLean.Impl.ISA.X86.VerifyUnlockModeInitialized

/-!
  # The reached x86-64 version write

  The constructor's real return loads the version from the
  selected transaction and invokes the linked Write entry with
  the same receiver. The version source and return address are
  distinct stack objects.

  Checked claims:
  * The version is read from transaction offset 48 and saved at local offset 140.
  * The checked trace includes the exact CALL with RDX equal to four.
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

/-- The call site reacquires the verified constructor state. -/
theorem ModeInitialized.path (h : ModeInitialized method d ctor back) :
    CheckedTrace permissions d back := by
  obtain ⟨_, _, path, _, step, rfl⟩ := h.ret
  exact h.start.path.trans (path.tail step)

/-- The checked call to the writer retains the earlier transaction,
selected input and script. The version temporary has just been written. -/
structure ModeVersion (method : UInt8) (d ctor back call : State) : Prop where
  /-- The constructor has started a fresh hash. -/
  initialized : ModeInitialized method d ctor back
  /-- The linked version load and call continue from that RET. -/
  path : CheckedTrace permissions back call
  /-- The actual PC names the pinned Write image. -/
  pc : call.pc = coreAMD64Sha256WriteBase
  /-- The public entry is present in executable memory. -/
  text : Mapped coreAMD64Sha256WriteBase coreAMD64Sha256Write call.mem ∧
    UserSpan permissions.executable coreAMD64Sha256WriteBase coreAMD64Sha256Write.size
  /-- The local receiver survives in R13 and is passed in RDI. -/
  receiver : call.regs 7 = writerContext ∧ call.regs 13 = writerContext
  /-- RSI and RDX select the four-byte temporary. -/
  args : call.regs 6 = versionCell ∧ call.regs 2 = 4
  /-- RSP names the pushed return link. -/
  top : call.regs 4 = writerLink
  /-- The script, selected index, transaction and ANYONECANPAY bit survive. -/
  kept : call.regs 3 = d.regs 3 ∧ call.regs 14 = d.regs 14 ∧
    call.regs 15 = transaction ∧ call.regs 5 = payMask method
  /-- The reached CALL preserves the thread and direction bit. -/
  thread : call.fsBase = 0x6000 ∧ call.directionFlag = false
  /-- The stored version comes from the actual selected transaction. -/
  mem : call.mem = versionFrame back.mem coreAMD64SignatureHashBase hashSP transaction

/-- The ordinary writer's first linked call passes the four-byte
version temporary and retains the selected input and script. -/
theorem LegacyDecision.callModeVersion
    (h : LegacyDecision tx i coin hash signature key ptr address array method v u t d)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    ∃ ctor back call, ModeVersion method d ctor back call := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨ctor, back, init⟩ := h.initializeMode regular size bound
  have ex := h.entry.text.2
  have code := Eval.preserve (h.choice.path.trans init.path) h.entry.text.1 ex
  obtain ⟨_, call, steps, pc, fs, mem, top, body, idx, script, ctx, arg, mask, buf, len⟩ :=
    versionCall (f := back.flags) (fs := back.fsBase) code ex init.top init.receiver.1
      (init.kept.2.2.trans h.arguments.2.1) (readable (by decide))
      (writable (by decide) (by decide)) (writable (by decide) (by decide)) (by decide)
  rw [← init.pc] at steps
  have path : CheckedTrace permissions back call := steps
  obtain ⟨text, exec⟩ := ((h.memory size bound).source.writerCode size).2
  exact ⟨ctor, back, call, init, path, pc,
    ⟨Eval.preserve (init.path.trans path) text exec, exec⟩, ⟨arg, ctx⟩, ⟨buf, len⟩, top,
    ⟨script.trans init.kept.1, idx.trans init.kept.2.1, body, mask.trans init.receiver.2⟩,
    ⟨fs.trans init.thread.1, path.direction.trans init.thread.2⟩, mem⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
