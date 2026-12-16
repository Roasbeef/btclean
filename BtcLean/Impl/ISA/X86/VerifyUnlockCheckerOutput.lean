import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerBoolean
import BtcLean.Impl.ISA.X86.EvalCheckerPositive

/-!
  # Resume EvalChecksig with the actual checker result

  The measured result goes to the indexed Boolean slot. With flags
  clear, a false signature does not trigger the NULLFAIL error.
  A direct script then bypasses the cleanup branch at +594.

  Checked claims:
  * The reached stores change only the Boolean byte.
  * The ordinary epilogue receives one in EAX, the restored TLS
    and the helper stack pointer.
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
variable {buffer : Word} {last first middle : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat}

variable {i : Nat}

variable {start signed sigEntry keyEntry result : State} {target : Word}

variable [supplied : Core.CallerMemory (BitVec 64)] {copy : CheckerCopy} {deep : Bool}

/-- The original output byte receives the returned Boolean and
the helper reaches its ordinary success epilogue. -/
theorem KeyReturned.output {ok : Bool}
    (h : KeyReturned hash signature key ptr address array v u entry back copy ok deep)
    (size : hash.length = 20) :
    ∃ t, CheckedTrace permissions back t ∧ t.pc = coreAMD64EvalCheckSigBase + 605 ∧
      t.mem = storeLE 1 back.mem (sp + 178) (if ok then 1 else 0) ∧ t.fsBase = 0x6000 ∧
      t.regs 4 = helperSP ∧ t.regs 0 = 1 := by
  have code := h.memory.source.checkSigCode size
  have ex : UserSpan permissions.executable coreAMD64EvalCheckSigBase
      coreAMD64EvalCheckSig.size := executable (by decide) (by decide +kernel)
  have clear := (h.kept 13 (by decide)).trans h.start.kept.2.1
  have dst := (h.kept 15 (by decide)).trans h.start.kept.2.2.2.2.2
  have result : CheckedArrives permissions back (fun z =>
      z.pc = coreAMD64EvalCheckSigBase + 594 ∧
      z.mem = storeLE 1 back.mem (sp + 178) (if ok then 1 else 0) ∧
      z.fsBase = back.fsBase ∧ z.regs 4 = helperSP ∧ z.regs 0 = 1) := by
    cases ok
    · have path := negative (fs := back.fsBase) (f := back.flags) code ex h.frame.1
        h.result.2 clear dst (writable (by decide) (by decide)) (readable (by decide))
        (separate (by decide) (by decide) (by decide)) h.success
      rw [← h.result.1] at path
      exact path
    have path := positive (fs := back.fsBase) (f := back.flags) code ex h.frame.1
      h.result.2 dst (writable (by decide) (by decide))
    rw [← h.result.1] at path
    exact path
  obtain ⟨_, z, path, pc, mem, tls, top, one⟩ := result
  have trace : CheckedTrace permissions back z := path
  obtain ⟨n, count, room⟩ := h.memory.direct size
  have measured : readLE z.mem (helperSP + 76) 4 = word n := by
    rw [mem]
    exact ((separate (by decide) (by decide) (by decide) :
      DisjointRead (sp + 178) 1 (helperSP + 76) 4).read_store ..).trans count
  obtain ⟨_, t, steps, next, seg, same, regs⟩ := localCode
    (fs := z.fsBase) (f := z.flags) (Eval.preserve trace code ex) ex top
      (readable (by decide)) measured room
  rw [← pc] at steps
  exact ⟨t, trace.trans steps, next, same.trans mem, seg.trans (tls.trans h.frame.2.1),
    (congrFun regs 4).trans top, (congrFun regs 0).trans one⟩

omit supplied in
/-- Writing the Boolean slot preserves both saved guard words,
the six registers and the original link at +13704. -/
theorem checkerOutputSaved (saved : HelperSaved m r)
    (guard : readLE m (helperSP + 120) 8 = readLE m (0x6000 + 40) 8)
    (link : readLE m (helperSP + 184) 8 = coreAMD64EvalScriptBase + 13704)
    (ok : Bool := false) :
    let heap := storeLE 1 m (sp + 178) (if ok then 1 else 0)
    HelperSaved heap r ∧
    readLE heap (helperSP + 120) 8 = readLE heap (0x6000 + 40) 8 ∧
    readLE heap (helperSP + 184) 8 = coreAMD64EvalScriptBase + 13704 := by
  simp (disch := first | apply separate <;> decide | fail) only
    [HelperSaved, DisjointRead.read_store]
  exact ⟨saved, guard, link⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
