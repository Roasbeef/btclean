import BtcLean.Impl.ISA.RV64.VerifySavedReturn
import BtcLean.Impl.ISA.RV64.VerifyDiscardFrame
import BtcLean.Impl.ISA.Spend.SavedNops

/-!
  # Testing a locking script after the RV64 P2SH copy

  The original locking script, loaded template predicates and
  witness cursors survive both interpreter calls and all four
  allocations. Neither predicate matches a string of OP_NOPs.

  Checked claims:
  * The original inputs give the required template environment
    after the verified protected reads.
  * Both copies of the number survive the template calls.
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
  {flags : Script.Flags} {witness : List (List UInt8)} {remaining : Word → Prop}

/-- The saved script and witness inputs still describe the same
locking script and witness after both interpreter invocations. -/
theorem Suffix.savedTests
    (h : Suffix p live remaining m bias sp low guard r flags witness)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (locking : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard (r 11)
      data stop (List.replicate (k + 1) 97))
    (readable : Span p.readable data (k + 1))
    (object : Protected live sp low (r 15) (r 11) 32)
    (script : Protected live sp low (r 15) data (k + 1))
    (write : Span p.writable low 144)
    (keep : ∀ a len, Protected live sp low (r 15) a len → readLE t.mem a len = readLE m a len) :
    TemplateEnv p t.mem (bias + coreRV64VerifyScriptBase) sp (templateLow sp)
        guard (selected bias r) r flags.witness witness.isEmpty ∧
    ClearSafe (bias + coreRV64VerifyScriptBase) sp (selected bias r) r flags.witness := by
  have miss : Nonmatching p m (r 11)
      (Slots (templateLow sp) sp (Protected live sp low (r 15))) := by
    refine .inr ⟨data, stop, _, locking.storage, locking.view, locking.ptr, ?_,
      ⟨object.2.2.templates, object.2.2.clear, object⟩, ?_, Spend.noNopTemplates k⟩
    · simpa using readable
    · rw [List.length_replicate]
      exact ⟨script.2.2.templates, script.2.2.clear, script⟩
  obtain ⟨tests, reserve, clear⟩ :=
    h.testsFor loaded frames env locking (fun _ _ _ => rfl) miss
  refine ⟨tests.afterEval (s := ⟨0, r, m⟩) (t := t) ?_ (fun safe => keep _ _ safe) reserve,
    clear⟩
  intro a code mapped ex span
  exact (Protected.ofText write ex span (outsideText frames env ex.2)).mapped keep mapped

/-- The template calls preserve the original and saved vector
headers and both serialized numbers outside their scratch slots. -/
theorem SavedNumber.routed {err : Word}
    (both : SavedNumber sp buf fresh dst ptr n m)
    (change : Routed sp (templateLow sp) m heap)
    (pos : 0 < n) (bound : n ≤ 16)
    (front : Outside sp err buf 1) (elem : Outside sp err fresh 24)
    (rear : Outside sp err dst 24) (target : Outside sp err ptr 1) :
    SavedNumber sp buf fresh dst ptr n heap := by
  have keep : Preserved sp err m heap :=
    fun a k safe => change.2.2.1 a k safe.clear safe.templates
  have words := change.1
  unfold Keeps at words
  refine ⟨?_, ?_, keep.number elem front pos bound both.2.2.1,
    keep.number rear target pos bound both.2.2.2⟩
  · simpa (disch := decide) only [Output.Header, BitVec.add_assoc, words] using both.1
  · simpa (disch := decide) only [Output.Header, BitVec.add_assoc, words] using both.2.1

end BtcLean.Impl.ISA.RV64.Verify
