import BtcLean.Impl.ISA.X86.VerifySavedPairMethodDecisionData
import BtcLean.Impl.ISA.X86.VerifyUnlockModeVersion

/-!
  # The first writer call on the flagged regular signing path

  The regular branch starts at SignatureHash +171. Use the same
  transaction and method at the checked constructor and the following
  four-byte version request.

  Checked claims:
  * A regular method enters the linked SHA constructor and returns at +230.
  * The next checked call supplies the selected transaction version.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open Eval.LegacyHash
open Core.Legacy (image)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address : Word} {method : UInt8}
  {flags : Script.Flags} {origin target u t d : State}
  {tx : Tx} {i : Nat} {coin : Coin}

/-- A regular method reaches the mapped writer constructor with the
original script, method and transaction address. -/
theorem MethodDecision.modeCtor
    (h : MethodDecision flags tx i coin hash signature key ptr address method origin target u t d)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    ∃ ctor, ModeCtor method d ctor := by
  obtain ⟨_, _, _, top, _, _, full, tls, df⟩ := h.arguments
  have kind := h.choice.slots.2.2.1
  have code := Eval.preserve h.choice.path h.entry.text.1 h.entry.text.2
  have ex := h.entry.text.2
  obtain ⟨_, a, start, pos, seg, clear, rsp, txAt, idx, script, ctx, flag, _⟩ :=
    modeSetup (method := method) (f := d.flags) (fs := d.fsBase) code ex top df
      (readable (by decide))
      (writable (by decide) (by decide))
      (by change (BitVec.truncate 32 _).zeroExtend 64 = _; rw [kind]; unfold baseType; bv_decide)
      (by change (BitVec.truncate 32 _).zeroExtend 64 = _; rw [full]; bv_decide)
  have pc : d.pc = coreAMD64SignatureHashBase + 171 := by
    rw [h.choice.pc, destination, ite_eq_right regular]
  rw [← pc] at start
  have path : CheckedTrace permissions d a := start
  obtain ⟨_, ctor, call, dest, fs, mem, stack, body, index, bx, obj, arg, bp⟩ :=
    modeCall (f := a.flags) (fs := a.fsBase) (Eval.preserve path code ex) ex rsp ctx flag
      (writable (by decide) (by decide)) (writable (by decide) (by decide)) (by decide)
  rw [← pos] at call
  have run : CheckedTrace permissions d ctor := path.trans call
  rw [clear] at mem
  exact ⟨ctor, run, dest, stack, ⟨arg, obj⟩, bp, ⟨bx.trans script, index.trans idx,
    body.trans txAt⟩, ⟨fs.trans (seg.trans tls), run.direction.trans df⟩, mem⟩

/-- The ordinary constructor executes on the same selected transaction
and script. Its actual return reaches the version copy. -/
theorem MethodDecision.initializeMode
    (h : MethodDecision flags tx i coin hash signature key ptr address method origin target u t d)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    ∃ ctor back, ModeInitialized method d ctor back := by
  let _supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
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

/-- The ordinary writer's first linked call passes the four-byte
version temporary and retains the selected input and script. -/
theorem MethodDecision.callVersion
    (h : MethodDecision flags tx i coin hash signature key ptr address method origin target u t d)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    ∃ ctor back call, ModeVersion method d ctor back call := by
  let _supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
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

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
