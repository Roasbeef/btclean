import BtcLean.Impl.ISA.X86.ConstructBlocks
import BtcLean.Impl.ISA.X86.VerifierRun

/-!
  # The constructors of btcd's ECDSA verifiers on x86-64

  newBaseSigVerifier and newBaseSegwitSigVerifier return a tagged record of 288
  bytes in the frame of the caller. The tag 1 selects the verifier for a legacy
  script, and the tag 2 the one for a version-zero witness program. The fields
  of the base verifier follow the tag.

  Checked claims:
  * Every run returns the error of the parser, or nil and the verifier of the
    script code after the last executed OP_CODESEPARATOR.
-/

namespace BtcLean.Impl.ISA.X86.SigParse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.Segwit (Holds)
open BtcLean.Impl.ISA.Spend (parsed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth d fee : Nat} {I : Word → Prop}
  {start : Memory} {s : State} {q : Args} {flags : Script.Flags} {sig key script : List UInt8}
  {cur : Cursor} {w : Bool}

/-- Every run of a constructor returns the answer of the parser and the tagged
verifier. -/
theorem construct_run
    (enter : GoEnter p H depth 352 (Construct.here w) (Construct.text w) I start s)
    (code : Linked p I start (Construct.here w, Construct.text w))
    (needs : Builds p lib H d fee I start) (deep : 560 + d ≤ depth) (args : q.At key sig s.regs)
    (inputs : Inputs p H ⟨s.regs 4, depth, 352⟩ s.mem q flags sig key)
    (scriptAt : ScriptAt p H ⟨s.regs 4, depth, 352⟩ s.mem q.vm cur script)
    (fits : cur.Fits script) (room : parseCost H fee ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      Issue p H (parsed flags sig key) (t.regs 0) (t.regs 3) s.mem t.mem ∧
      (parsed flags sig key = .ready → readLE t.mem (s.regs 4 + 8) 1 = Construct.tag w ∧
        Holds t.mem (s.regs 4 + 8 + 8) ((Verifier.made q cur).fields (script.drop cur.sep) sig key
          (sig.getLast (List.ne_nil_of_length_pos inputs.filled)))) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 344)] (parseCost H fee) s.mem t.mem)
      s := by
  have user := needs.parser.user
  have low : Construct.layout.frame ≤ depth := (show 400 ≤ 560 + d by omega).trans deep
  have wide : 400 + (160 + d) ≤ depth := by omega
  have some' : 8 ≤ 160 + d := by omega
  have kept := Kept.opening (L := Construct.layout) (d := 160 + d) enter wide (by decide)
  have top : s.regs 4 - word 400 + word 400 = s.regs 4 := BitVec.sub_add_cancel _ _
  have up : s.regs 4 - word 400 + word 408 = s.regs 4 + 8 := by rw [word, word]; bv_decide
  have run : Runs (Construct.here w) (s.regs 4 - word 400 + word 400) (s.regs 14) s := by
    rw [top]
    exact enter.run
  have inputs' : Inputs p H ⟨s.regs 4 - word 400, 160 + d, Construct.layout.top⟩ s.mem q flags sig
      key := inputs.within enter.frame wide le_rfl
  have script' : ScriptAt p H ⟨s.regs 4 - word 400, 160 + d, Construct.layout.top⟩ s.mem q.vm cur
      script := scriptAt.within enter.frame wide le_rfl
  have close {l cost m} (h : Kept p H Construct.layout (s.regs 4 - word 400) (s.regs 14) (160 + d) I
      start s.mem l cost m) := Kept.close enter h low
  generalize s.regs 4 - word 400 = sp at *
  refine Served.block (Construct.begin kept code user some' run args)
    fun t ⟨m, h0, at0, args0⟩ => ?_
  have k0 := h0.entered at0 some'
  have i0 := inputs'.after k0
  have j0 := script'.after k0
  have calls : 8 + (152 + d) ≤ 160 + d := by omega
  have below : 176 ≤ 8 + Construct.layout.top := by decide
  have area : (StackArea.mk sp (160 + d) Construct.layout.top).callee 8 (152 + d) 176 =
      ⟨t.regs 4, 152 + d, 176⟩ :=
    congrArg (fun b => (⟨b, 152 + d, 176⟩ : StackArea)) at0.1.stack.symm
  have lent := i0.within (k := 8) (d := 152 + d) (top := 176) k0.frame calls below
  have lent' := j0.within (k := 8) (d := 152 + d) (top := 176) k0.frame calls below
  rw [area] at lent lent'
  refine (verifier_run (at0.enter h0.frame needs.verifier calls below (by cases w <;> decide)) needs
    le_rfl args0 lent lent' fits (by have := k0.effect.grown.room; omega)).bind
    fun u ⟨back, issue, holds, effect⟩ => ?_
  have h1 := k0.join (k0.rebase.replied at0 some' effect (of_decide_eq_true rfl) (by decide))
  have back1 := at0.back back
  have place : t.regs 4 + 8 = sp := by
    rw [at0.1.stack]
    bv_decide
  rw [place] at holds
  refine Served.block (Construct.finish (ok := decide (u.regs 0 = 0)) h1.rebase code user
    enter.canonical back1 rfl) fun v ⟨run2, h2, v0, v3, mem2⟩ => .done ⟨by rwa [up] at run2,
      ?_, fun ready => ?_, (close (h1.join h2)).weaken (by omega)⟩
  · have later := (issue.after k0.frame h2).before k0.effect.grown
    rw [v0, v3]
    by_cases zero : u.regs 0 = 0
    · rw [ite_eq_left (decide_eq_true zero)]
      rw [issue.ready_iff.mp zero]
      exact ⟨zero, rfl⟩
    rwa [ite_eq_right (by simpa using zero)]
  have none : u.regs 0 = 0 := issue.ready_iff.mpr ready
  rw [← up, mem2, none]
  exact Construct.copied (holds ready)

end BtcLean.Impl.ISA.X86.SigParse
