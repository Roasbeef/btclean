import BtcLean.Impl.ISA.X86.VerifyNullEncoded
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerCall

/-!
  # Dispatching the x86-64 checker with the null slot

  Checked claims:
  * The original virtual table selects CheckECDSASignature.
  * The indirect CALL preserves the two input slots and installs the actual link.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (headers)
open Eval.Checker
open Eval.Consensus (argument)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {hash key : List UInt8}
  {origin start t done last target before checked entry out final first
    s u v w z sigEntry signed keyEntry middle result back prev ip : State}
  {m heap : Memory} {array : Word}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- The checker sees the actual script, null signature and key slots
with the original return PC on top of its stack. -/
structure NullMethod (flags : Script.Flags) (hash key : List UInt8) (array : Word)
    (last out result entry : State) : Prop where
  /-- The two encoding returns precede this dispatch. -/
  encoded : NullEncoded flags hash key array last out result
  /-- The loaded virtual-call target receives all five arguments. -/
  call : CheckerCall array result entry
  /-- The table and resolved target remain available at entry. -/
  mapped : CheckerImage entry.mem
  /-- Both slots are still in the original array. -/
  stack : ItemStack permissions live entry.mem sp array 4 [(0, []), (keySlot, key)]

/-- The caller writes its success byte and takes the indirect CALL
through the loaded checker object to the measured method. -/
theorem NullEncoded.enterMethod
    (h : NullEncoded flags hash key array last out result)
    (b : NullBuiltPush flags hash key array origin start t done last)
    (writes : FindWrites last.mem out.mem) (size : hash.length = 20) :
    ∃ entry, NullMethod flags hash key array last out result entry := by
  obtain ⟨_, _, _, _, pub⟩ := h.path
  have r := b.pushed.returned
  have pc := pub.pc
  have ok := pub.ok
  obtain ⟨top, tls, df⟩ := pub.frame
  have saved := h.saved
  have src := h.source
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
  have mode := h.receiver b writes
  have after := src.after (heap := s.mem) fun a n ext =>
    reads a n (ext.2.storeField 3592 288 (by decide)) (ext.2.storeField 3888 4 (by decide))
  have reloaded := after.checker size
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
  have fresh := src.after (heap := entry.mem) fun a n ext =>
    call.reads a n (ext.2.storeField 3592 288 (by decide)) (ext.2.storeField 3888 4 (by decide))
  refine ⟨entry, h, call, fresh.checker size, ?_⟩
  have frame : Scan.Framed result.mem entry.mem findScratch 300 :=
    fun a n gap => call.reads _ _ (gap.storeField 0 288 (by decide))
      (gap.storeField 296 4 (by decide))
  apply h.stack.after
  · apply h.stack.header.after
    intro i hi
    exact frame _ _
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead findScratch 300 (sp + 1984#64) 24).field i _ hi)
  intro a n away
  exact frame _ _ (away _ _ (held (by decide)))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
