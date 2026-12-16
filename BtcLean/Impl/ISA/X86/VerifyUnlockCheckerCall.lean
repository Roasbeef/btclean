import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerSite
import BtcLean.Impl.ISA.X86.EvalCheckerCall

/-!
  # Call the loaded transaction checker

  The checker pointer comes from the actual saved argument after
  FindAndDelete and both encoding checks. The local success byte
  is separate from this pointer and the two table reads.

  Checked claims:
  * The checked path reaches the linked ECDSA method with the
    original vectors, active script and base version.
  * Only the link and the encoding-success spill change in memory.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Checker
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat} {data : Word}

variable {i : Nat}

variable {start signed sigEntry keyEntry result : State} {target : Word}

/-- The actual FF 10 transfer preserves the caller registers while
passing the checker, the two retained vectors and the active script. -/
structure CheckerCall (array : Word) (result entry : State) : Prop where
  /-- The checked call includes the branch on encoding success. -/
  trace : CheckedTrace permissions result entry
  /-- The target comes from the loaded ECDSA slot. -/
  pc : entry.pc = coreAMD64CheckECDSASignatureBase
  /-- The caller writes one local byte and pushes the next address. -/
  mem : entry.mem = storeLE 8 (storeLE 1 result.mem (helperSP + 8) 1)
    (helperSP - 8) (coreAMD64EvalCheckSigBase + 716)
  /-- The call has the right stack, TLS and direction. -/
  frame : entry.regs 4 = helperSP - 8 ∧ entry.fsBase = 0x6000 ∧ entry.directionFlag = false
  /-- The five argument registers come from the caller. -/
  args : entry.regs 7 = 0x4800 ∧ entry.regs 6 = array ∧ entry.regs 2 = array + 24 ∧
    entry.regs 1 = scriptCode ∧ entry.regs 8 = 0
  /-- The callee-save set is unchanged at entry. -/
  saved : ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → entry.regs j = result.regs j

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The measured caller loads both pointers and reaches the checked
method with the original signature and key header addresses. -/
theorem CheckedEncodings.call
    (h : CheckedEncodings hash signature key array ptr address v u result)
    (size : hash.length = 20) : ∃ entry, CheckerCall array result entry := by
  obtain ⟨src, _⟩ := h.checker size
  obtain ⟨_, _, _, _, checks⟩ := h.1
  obtain ⟨_, _, _, prior⟩ := checks.prior
  obtain ⟨_, _, _, built⟩ := prior.returned.scan.start.1
  have r := built.pushed.returned
  obtain ⟨pc, ok, top, tls, df, saved⟩ := checks.state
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
  have mode := h.2.2.2.2.2.2.1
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
  exact ⟨entry, trace, target, link, ⟨rsp, fs.trans (thread.trans tls), trace.direction.trans df⟩,
    ⟨obj, sig.trans ((saved 5 (by decide)).trans r.vectors.1),
      key.trans ((saved 12 (by decide)).trans r.vectors.2), script, ver⟩, live⟩

omit supplied in
/-- The checked link and spill are the only possible effects of the call. -/
theorem CheckerCall.reads (call : CheckerCall array result entry) :
    EncodingReads result.mem entry.mem := by
  intro a n stack spill
  rw [call.mem]
  exact ((stack.storeField 280 8 (by decide)).read_store ..).trans
    ((spill.storeField 0 1 (by decide)).read_store ..)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
