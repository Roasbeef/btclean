import BtcLean.Impl.ISA.RV64.VerifyInheritedInputs
import BtcLean.Impl.ISA.RV64.VerifyFinishNumber

/-!
  # The linked RV64 return after counting a live stack

  The reader uses the upper part of the insertion helper's old
  frame. Both fresh allocations lie outside that live range.

  Checked claims:
  * The locking script can run 1 through 201 OP_NOPs with a real
    inherited item and no extra allocation.
  * The verifier tests the original number and returns success after
    the two matching releases.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open Eval.Numeric (owned)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {s t : State}
  {bias sp low guard fn canary buf fresh : Word} {n : Nat}
  {live remaining : Word → Prop} {response : State → Option State}

/-- A second script of one through 201 OP_NOPs returns the original
number to the verifier, which accepts and releases both allocations
with P2SH, WITNESS and CLEANSTACK off. -/
theorem finishNumericNops {data stop : Word} {count : Nat}
    (pos : 0 < n) (bound : n ≤ 16)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (witness : r 13 &&& 2048 = 0) (clean : r 13 &&& 256 = 0)
    (locking : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard (r 11)
      data stop (List.replicate (count + 1) 97))
    (limit : count < 201) (readable : Span p.readable data (count + 1))
    (object : Protected live sp low (r 15) (r 11) 32)
    (script : Protected live sp low (r 15) data (count + 1))
    (reader : Span live (bias + coreRV64EvalScriptBase + 0xa50a) coreRV64GetOp.size)
    (table : Protected live sp low (r 15)
      (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size)
    (read : DataAccess p.readable
      (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64 + BitVec.ofNat 64 (4 * 18)) 4)
    (num : Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n)
    (h : Legacy p live remaining m bias sp low guard r)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s)
    (bit : readLE s.mem (sp + 8) 8 = 0)
    (copy : EmptyCopy s.mem sp) (saved : Saved s.mem sp canary r)
    (byte : Number.Allocation live p buf)
    (item : StackMove.Allocation (owned live buf) p fresh)
    (header : Output.Header s.mem (sp + 56) fresh (fresh + 24) (fresh + 24))
    (holds : Output.Holds s.mem fresh buf (buf + 1) (Script.ScriptNum.encode n))
    (keep : ∀ a k, Protected live sp low (r 15) a k → readLE s.mem a k = readLE m a k)
    (runtime : ∀ start, CheckedTrace p s start →
      start.pc = bias + coreRV64VerifyScriptBase + 380 →
      Releases p remaining response (bias + coreRV64VerifyScriptBase) sp fresh buf 1 start) :
    ∃ t, CheckedTrace p s t ∧
      ThroughCleanup p remaining response (bias + coreRV64VerifyScriptBase) sp fresh buf 1 t
        (Returned r remaining m sp low true 0) := by
  have top : child sp = low + 144 := num.number.stack
  have cur := h.loaded loaded frames num.number.write keep
  have warm := h.environment num env keep
  have pk := locking.protectedReads num.number.write object
    (by rw [List.length_replicate]; exact script) reader h.cell keep
  have ⟨_, _, _, _, _, _, _, dataField, err, _⟩ := call
  have endPtr : readLE s.mem (sp + 64) 8 = fresh + 24 := by
    have eq := header.2.1
    rw [BitVec.add_assoc] at eq
    exact eq
  obtain ⟨u, trace, witness', ret, yes, vec, active, flag, words, stable, effect⟩ :=
    evaluateNops (depth := 1) cur frames warm call (by decide) ⟨.inr dataField, err⟩ pk
      limit readable (object.reader top) (num.countData table read keep) saved
      (by decide) header.1 endPtr
  obtain ⟨prior, scratch, changed⟩ := splitReader effect
  have lower : Span live (child sp + -112) 112 := by
    rw [top, BitVec.add_assoc]
    exact num.move.frame
  have data' : Output.Holds prior fresh buf (buf + 1) (Script.ScriptNum.encode n) := by
    have len : (Script.ScriptNum.encode n).length = 1 := by interval_cases n <;> decide +kernel
    exact ⟨holds.1.after fun i hi => scratch _ _ ((positiveApart item lower).field i 8 hi),
      fun i hi => (scratch.byte (byte.1.apart lower) (len ▸ hi)).trans (holds.2 i hi)⟩
  have outside {a : Word} {k : Nat} (alloc : Heap.Fresh live p.readable p.writable 0 0 a k) :
      Outside sp (r 15) a k :=
    ⟨(alloc.apart (h.frame.mono h.subset)).flip, (alloc.apart num.reserved.frame).flip,
      fun nz => (alloc.apart ((h.status nz).mono h.subset)).flip⟩
  have main := h.frame.mono h.subset
  have gap : Outside sp (r 15) fresh 24 :=
    ⟨positiveApart item main, positiveApart item num.reserved.frame,
      fun nz => positiveApart item ((h.status nz).mono h.subset)⟩
  obtain ⟨text, _, span, _⟩ := h.decision num loaded frames env stack link saved keep
  obtain ⟨t, path, choice, effect, flag, copy', saved', one⟩ :=
    testInherited (cur.context frames) call copy bit pos bound byte item (outside byte) gap
      header data' text (span.mono h.subset)
      ⟨u, trace, witness', ret, yes, vec, active, flag, changed, words, stable⟩
  have final := fun a k (ok : Protected live sp low (r 15) a k) =>
    (effect a k ok.2.2).trans ((scratch a k (ok.reader top)).trans (keep a k ok))
  obtain ⟨code, clear, _, cleanup⟩ := h.decision num loaded frames env stack link saved' final
  have slot := positiveSlot h.subset env h.status item
  have done := finishPlain code clear frames.2.1 witness flag clean choice cleanup
    env.value.2.2.clear env.value.2.2.templates one copy' gap.clear gap.templates slot
    (fun start trace => runtime start (path.trans trace))
  exact ⟨t, path, throughPlain (fun a k ok => final a k ⟨ok.1.mono h.subset, ok.2⟩) done⟩

end BtcLean.Impl.ISA.RV64.Verify
