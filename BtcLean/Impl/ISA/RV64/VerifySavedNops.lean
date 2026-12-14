import BtcLean.Impl.ISA.RV64.VerifySavedStack
import BtcLean.Impl.ISA.RV64.VerifyInheritedInputs
import BtcLean.Impl.ISA.RV64.VerifyFinishNumber

/-!
  # Evaluating an RV64 locking script with both stacks live

  Checked claims:
  * One through 201 OP_NOPs leave the selected witness, the P2SH
    bit and both copies of the numeric stack intact.
  * The successful return goes to offset 328 of the verifier.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Numeric (owned own Success Both ViaNew)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap out : Memory} {r : Nat → Word}
  {bias sp low guard fn canary data stop buf fresh dst ptr a : Word} {count n k : Nat} {op : UInt8}
  {live : Word → Prop} {response : State → Option State} {s t u : State}



/-- A locking script of one through 201 NOPs returns success with
both the main and P2SH stacks still holding the same number. -/
theorem evaluateSavedNops {remaining : Word → Prop}
    (pos : 0 < n) (bound : n ≤ 16)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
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
    (bit : readLE s.mem (sp + 8) 8 = 1)
    (saved : Saved s.mem sp canary r)
    (byte : Number.Allocation live p buf)
    (item : StackMove.Allocation (owned live buf) p fresh)
    (vec : StackMove.Allocation (sourceLive live buf fresh) p dst)
    (alloc : Number.Allocation (vectorLive live buf fresh dst) p ptr)
    (both : SavedNumber sp buf fresh dst ptr n s.mem)
    (keep : ∀ a k, Protected live sp low (r 15) a k → readLE s.mem a k = readLE m a k) :
    CheckedArrives p s (fun t =>
      t.pc = bias + coreRV64VerifyScriptBase + 328 ∧ t.regs 10 = 1 ∧
      t.regs 26 = sp + 56 ∧ t.regs 18 = s.regs 18 ∧ Live r sp guard t.regs ∧
      readLE t.mem (sp + 8) 8 = 1 ∧ Saved t.mem sp canary r ∧
      SavedNumber sp buf fresh dst ptr n t.mem ∧
      ∀ a k, Protected live sp low (r 15) a k → readLE t.mem a k = readLE m a k) := by
  have top : child sp = low + 144 := num.number.stack
  have cur := h.loaded loaded frames num.number.write keep
  have warm := h.environment num env keep
  have pk := locking.protectedReads num.number.write object
    (by rw [List.length_replicate]; exact script) reader h.cell keep
  have ⟨_, _, _, _, _, _, _, dataField, err, _⟩ := call
  obtain ⟨header, shadow, original, copied⟩ := both
  have endPtr : readLE s.mem (sp + 64) 8 = fresh + 24 := by
    have eq := header.2.1
    rw [BitVec.add_assoc] at eq
    exact eq
  obtain ⟨u, trace, witness', ret, yes, cursor, active, flag, words, stable, effect⟩ :=
    evaluateNops (depth := 1) cur frames warm call (by decide) ⟨.inr dataField, err⟩ pk
      limit readable (object.reader top) (num.countData table read keep) saved
      (by decide) header.1 endPtr
  obtain ⟨prior, scratch, changed⟩ := splitReader effect
  have lower : Span live (child sp + -112) 112 := by
    rw [top, BitVec.add_assoc]
    exact num.move.frame
  have frame := h.frame.mono h.subset
  have stableNumber {slot payload : Word}
      (slotGap : Outside sp (r 15) slot 24) (byteGap : Outside sp (r 15) payload 1)
      (slotLow : DisjointRead (child sp + -112) 112 slot 24)
      (byteLow : DisjointRead (child sp + -112) 112 payload 1)
      (input : Output.Holds s.mem slot payload (payload + 1) (Script.ScriptNum.encode n)) :
      Output.Holds u.mem slot payload (payload + 1) (Script.ScriptNum.encode n) := by
    have len : (Script.ScriptNum.encode n).length = 1 := by interval_cases n <;> decide +kernel
    apply changed.number slotGap byteGap pos bound
    exact ⟨input.1.after fun i hi => scratch _ _ (slotLow.field i 8 hi),
      fun i hi => (scratch.byte byteLow (len ▸ hi)).trans (input.2 i hi)⟩
  have front := numberOutside num frame (fun _ x => x) byte
  have elem := numberOutside num frame (fun _ x => .inl x) item
  have rear := numberOutside num frame (fun _ x => .inl (.inl x)) vec
  have target := numberOutside num frame (fun _ x => .inl (.inl (.inl x))) alloc
  have first : Span (sourceLive live buf fresh) (child sp + -112) 112 :=
    lower.mono (fun _ x => .inl (.inl x))
  have second : Span (vectorLive live buf fresh dst) (child sp + -112) 112 :=
    first.mono (fun _ x => .inl x)
  refine ⟨u, trace, ret, yes, cursor, witness', active, flag.trans bit, stable,
    ⟨?_, ?_, stableNumber elem front (positiveApart item lower) (byte.1.apart lower) original,
      stableNumber rear target (vec.1.apart first) (alloc.1.apart second) copied⟩, ?_⟩
  · simp only [Output.Header, BitVec.add_assoc] at header ⊢
    unfold Keeps at words
    simpa (disch := decide) only [words] using header
  · simp only [Output.Header, BitVec.add_assoc] at shadow ⊢
    unfold Keeps at words
    simpa (disch := decide) only [words] using shadow
  · intro a k ok
    exact (changed a k ok.2.2).trans ((scratch a k (ok.reader top)).trans (keep a k ok))

end BtcLean.Impl.ISA.RV64.Verify
