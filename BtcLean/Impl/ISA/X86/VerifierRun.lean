import BtcLean.Impl.ISA.X86.ParserRun
import BtcLean.Impl.ISA.X86.VerifierBlocks
import BtcLean.Impl.ISA.X86.VerifierNeeds

/-!
  # ParseBaseSigVerifier of btcd on x86-64

  The routine parses the signature and the key and builds the record of a base
  verifier. The script code is the part of the current script after the last
  executed OP_CODESEPARATOR.

  Checked claims:
  * Every run returns the error of the parser, or nil and the filled record.
-/

namespace BtcLean.Impl.ISA.X86.SigParse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.Segwit (Holds)
open BtcLean.Impl.ISA.Spend (Parsed parsed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- An error is nil exactly after success. -/
theorem Issue.ready_iff {p : Permissions} {H : GoHeap} {out : Parsed} {tag value : Word}
    {m heap : Memory} (h : Issue p H out tag value m heap) : tag = 0 ↔ out = .ready := by
  cases out with
  | encoding failure =>
    rw [h.1]
    exact ⟨fun bad => absurd bad (by decide), nofun⟩
  | malformed =>
    rw [h.1]
    exact ⟨fun bad => absurd bad (by decide), nofun⟩
  | ready => exact ⟨fun _ => rfl, fun _ => h.1⟩

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth d fee : Nat} {I : Word → Prop}
  {start : Memory} {s : State} {q : Args} {flags : Script.Flags} {sig key script : List UInt8}
  {cur : Cursor}

/-- Every run of the routine returns the answer of the parser and the record of
the verifier. -/
theorem verifier_run
    (enter : GoEnter p H depth 176 Verifier.here btcdAMD64ParseBaseSigVerifier I start s)
    (needs : Builds p lib H d fee I start) (deep : 152 + d ≤ depth) (args : q.At key sig s.regs)
    (inputs : Inputs p H ⟨s.regs 4, depth, 176⟩ s.mem q flags sig key)
    (scriptAt : ScriptAt p H ⟨s.regs 4, depth, 176⟩ s.mem q.vm cur script)
    (fits : cur.Fits script) (room : parseCost H fee ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      Issue p H (parsed flags sig key) (t.regs 0) (t.regs 3) s.mem t.mem ∧
      (parsed flags sig key = .ready → Holds t.mem (s.regs 4 + 8) ((Verifier.made q cur).fields
        (script.drop cur.sep) sig key (sig.getLast (List.ne_nil_of_length_pos inputs.filled)))) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 168)] (parseCost H fee) s.mem t.mem)
      s := by
  have user := needs.parser.user
  have code := needs.verifier
  have low : Verifier.layout.frame ≤ depth := (show 64 ≤ 152 + d by omega).trans deep
  have wide : 64 + (88 + d) ≤ depth := by omega
  have some' : 8 ≤ 88 + d := by omega
  have kept := Kept.opening (L := Verifier.layout) (d := 88 + d) enter wide (by decide)
  have top : s.regs 4 - word 64 + word 64 = s.regs 4 := BitVec.sub_add_cancel _ _
  have up : s.regs 4 - word 64 + word 72 = s.regs 4 + 8 := by rw [word, word]; bv_decide
  have run : Runs Verifier.here (s.regs 4 - word 64 + word 64) (s.regs 14) s := by
    rw [top]
    exact enter.run
  have inputs' : Inputs p H ⟨s.regs 4 - word 64, 88 + d, Verifier.layout.top⟩ s.mem q flags sig
      key := inputs.within enter.frame wide le_rfl
  have script' : ScriptAt p H ⟨s.regs 4 - word 64, 88 + d, Verifier.layout.top⟩ s.mem q.vm cur
      script := scriptAt.within enter.frame wide le_rfl
  have close {l cost m} (h : Kept p H Verifier.layout (s.regs 4 - word 64) (s.regs 14) (88 + d) I
      start s.mem l cost m) := Kept.close enter h low
  generalize s.regs 4 - word 64 = sp at *
  refine Served.block (Verifier.begin kept code user some' run args)
    fun t ⟨m, h0, at0, args0⟩ => ?_
  have k0 := h0.entered at0 some'
  have i0 := inputs'.after k0
  have calls : 8 + (80 + d) ≤ 88 + d := by omega
  have below : 64 ≤ 8 + Verifier.layout.top := by decide
  have lent : Inputs p H ⟨t.regs 4, 80 + d, 64⟩ t.mem q flags sig key := by
    have inner := i0.within (k := 8) (d := 80 + d) (top := 64) k0.frame calls below
    rwa [show (StackArea.mk sp (88 + d) Verifier.layout.top).callee 8 (80 + d) 64 =
      ⟨t.regs 4, 80 + d, 64⟩ from
        congrArg (fun b => (⟨b, 80 + d, 64⟩ : StackArea)) at0.1.stack.symm] at inner
  refine (parser_run (at0.enter h0.frame needs.parser.code calls below (by decide)) needs.parser
    le_rfl args0 lent (by have := k0.effect.grown.room; omega)).bind
    fun u ⟨back, kind, issue, effect⟩ => ?_
  have h1 := k0.join (k0.rebase.replied at0 some' effect (of_decide_eq_true rfl) (by decide))
  refine Served.block (Verifier.branch h1 code (at0.back back)) fun v ⟨run1, regs1, mem1⟩ => ?_
  rw [← mem1] at h1 issue
  rw [← regs1] at kind issue run1
  by_cases ready : parsed flags sig key = .ready
  · have none := issue.ready_iff.mpr ready
    rw [none, ite_eq_left rfl] at run1
    refine Served.block (Verifier.select h1 code user run1 (inputs'.after h1) (script'.after h1)
      fits) fun w ⟨run2, mem2, w0, w1, w2, w7, w11, w6, w10, w8⟩ => ?_
    rw [← mem2] at h1
    refine Served.block (Verifier.finish (ok := true) h1 code user some' enter.canonical run2)
      fun x ⟨run3, h2, x0, x3, mem3⟩ => .done ⟨by rwa [up] at run3, ?_, fun _ => ?_, ?_⟩
    · rw [ready]
      exact ⟨x0, x3⟩
    · rw [← up, mem3]
      exact Verifier.filled h1 (w0.trans (kind ready)) w1 w2 w7 w11 w6 w10 w8
    exact (close h2).weaken (by omega)
  have some'' := fun zero => ready (issue.ready_iff.mp zero)
  rw [ite_eq_right some''] at run1
  refine Served.block (Verifier.finish (ok := false) h1.rebase code user some' enter.canonical run1)
    fun x ⟨run3, h2, x0, x3, _⟩ => .done ⟨by rwa [up] at run3, ?_, fun bad => absurd bad ready,
      (close (h1.join h2)).weaken (by omega)⟩
  rw [x0, x3]
  exact (issue.after k0.frame h2).before k0.effect.grown

end BtcLean.Impl.ISA.X86.SigParse
