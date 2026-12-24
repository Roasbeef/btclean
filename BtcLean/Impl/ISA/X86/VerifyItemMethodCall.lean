import BtcLean.Impl.ISA.X86.VerifyItemMethodData
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodCall

/-!
  # Dispatch to the loaded x86-64 transaction checker with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * The checked call enters the installed ECDSA method.
  * The callee receives both slots, active script and base version.
  * Its six saved registers include the original Script flag word.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Core.SequencePool (signatureBuffer)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Script (payToPubKeyHashScript findAndDelete pushEncoding)

variable {buffer : Word} {last first middle after done : State}
  {flags : Script.Flags}

variable [supplied : Core.CallerMemory (BitVec 64)]

open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {origin target result signed checked call builder fin back : State}

/-- The loaded checker receives its five arguments along with
the actual +716 return link. The saved flag word and other
registers match the verifier's original invocation. -/
structure ItemAtMethod (flags : Script.Flags) (hash signature key : List UInt8)
    (ptr address array : Word) (result entry : State) : Prop where
  /-- A checked branch and indirect call enter the method. -/
  call : CheckerCall array result entry
  /-- The table slots and installed method remain mapped. -/
  mapped : CheckerImage entry.mem
  /-- Both operands and the active script remain owned. -/
  memory : ItemCheckerData hash signature key array ptr address entry.mem
  /-- The saved register set includes the original Script flags. -/
  kept : entry.regs 3 = 0 ∧ entry.regs 13 = Eval.Consensus.argument flags ∧
    entry.regs 5 = array ∧ entry.regs 12 = array + 24 ∧
    entry.regs 14 = registers 9 ∧ entry.regs 15 = sp + 178

/-- The successful key check reaches the relocated ECDSA method
on the same two vectors with the correct flags, script and link. -/
theorem ItemEncodingReady.enterMethod
    (h : ItemEncodingReady hash signature key ptr address array buffer last s t done out first)
    (run : ItemEncodingSuccess flags signature key ptr address array first signed result)
    (src : Source hash result.mem) (mask : last.regs 13 = Eval.Consensus.argument flags)
    (size : hash.length = 20) (limit : signature.length ≤ 520) :
    ∃ entry, ItemAtMethod flags hash signature key ptr address array result entry := by
  have data := h.methodData run src size limit
  obtain ⟨_, _, _, built⟩ := h.returned.scan.built
  have r := built.pushed.returned
  have pc := run.path.2.pc
  have ok := run.path.2.ok
  obtain ⟨top, tls, df⟩ := run.path.2.frame
  have saved : ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → result.regs j = last.regs j :=
    fun j hj => (run.kept j hj).trans (h.saved j hj)
  have code := src.checkSigCode size
  have ex := executable (a := coreAMD64EvalCheckSigBase)
    (n := coreAMD64EvalCheckSig.size) (by decide) (by decide +kernel)
  obtain ⟨_, s, path, next, thread, mem, keep⟩ :=
    success (fs := result.fsBase) (f := result.flags) code ex ok top
      (writable (by decide) (by decide))
  rw [← pc] at path
  have step : CheckedTrace permissions result s := path
  have reads : EncodingReads result.mem s.mem := by
    intro a n _ away
    rw [mem]
    exact (away.storeField 0 1 (by decide)).read_store ..
  have mode := data.mode.1
  have reloaded := (reads.source src).checker size
  have receiver : readLE s.mem helperSP 8 = 0x4800 :=
    (reads _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans mode
  obtain ⟨_, entry, taken, target, fs, link, rsp, obj, sig, key, script, ver, live⟩ :=
    Eval.Checker.invoke (r := s.regs) (fs := s.fsBase) (f := s.flags)
      (Eval.preserve step code ex) ex ((congrFun keep 4).trans top) ((congrFun keep 3).trans
        ((saved 3 (by decide)).trans r.mode.1))
      receiver reloaded.1 reloaded.2.1 (readable (by decide)) (readable (by decide))
      (readable (by decide)) (writable (by decide) (by decide))
  rw [← next] at taken
  have trace : CheckedTrace permissions result entry :=
    step.trans (show CheckedTrace permissions s entry from taken)
  rw [keep] at sig key live
  rw [mem] at link
  have call : CheckerCall array result entry :=
    ⟨trace, target, link, ⟨rsp, fs.trans (thread.trans tls), trace.direction.trans df⟩,
      ⟨obj, sig.trans ((saved 5 (by decide)).trans r.vectors.1),
        key.trans ((saved 12 (by decide)).trans r.vectors.2), script, ver⟩, live⟩
  have current := data.after call.reads size limit
  have kept : ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → entry.regs j = last.regs j :=
    fun j hj => (call.saved j hj).trans (saved j hj)
  exact ⟨entry, call, current.source.checker size, current,
    (kept 3 (by decide)).trans r.mode.1, (kept 13 (by decide)).trans mask,
    (kept 5 (by decide)).trans r.vectors.1, (kept 12 (by decide)).trans r.vectors.2,
    (kept 14 (by decide)).trans r.outputs.1, (kept 15 (by decide)).trans r.outputs.2⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
