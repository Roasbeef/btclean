import BtcLean.Impl.ISA.X86.ExecuteConstructorBuild
import BtcLean.Impl.ISA.X86.GoBlocks
import BtcLean.Impl.ISA.X86.ParserInputs
import BtcLean.Impl.ISA.X86.VerifierBlocks

/-!
  # The blocks of NewBaseSigVerifier on x86-64

  The routine clears its result, builds the record of a base verifier in its
  frame and copies the record to the result behind a tag. After an error the
  result is zero.

  Checked claims:
  * The routine passes its own arguments on.
  * After success the result holds the tag of a base verifier and the record.
-/

namespace BtcLean.Impl.ISA.X86.SigParse.Construct

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields Holds)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64NewBaseSigVerifierBase

/-- The frame of the routine. Above it lie the result of 288 bytes and the
seven argument slots. -/
abbrev layout : Layout := ⟨400, 344⟩

variable {p : Permissions} {H : GoHeap} {sp g link : Word} {depth cost : Nat} {I : Word → Prop}
  {start first : Memory} {s : State} {q : Args} {sig key code' : List UInt8}

/-- The routine clears the result and its own record and passes its arguments
on. -/
theorem begin (h : Kept p H layout sp g depth I start first [(400, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64NewBaseSigVerifier)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 400) g s) (args : q.At key sig s.regs) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first [(400, 8, link)] 0 m ∧
      Enters btcdAMD64ParseBaseSigVerifierBase (here + 143) sp g m u ∧ q.At key sig u.regs := by
  obtain ⟨a0, a3, a1, a7, a6, a8, a9⟩ := args
  have ex := code.1
  have text := code.now h.frame
  have guard := h.guard (k := 128) (by decide)
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [zero_add_word, run.stack, run.thread]
  refine ⟨user.read h.frame.guard.2.1, ?_⟩
  have low : (readLE s.mem (g + 16) 8).toNat < (sp + word 400 + -272).toNat := by
    rw [show sp + word 400 + -272 = sp + word 128 by rw [word, word]; bv_decide, guard.2]
    omega
  erw [ite_eq_right (Execute.above low)]
  x86_block text
  have bp : sp + word 400 - 8 = sp + word 392 := by rw [word, word]; bv_decide
  have down : sp + word 392 - 392 = sp := by rw [word]; bv_decide
  simp only [run.stack, bp]
  refine h.put user code 392 8 (of_decide_eq_true rfl) (by decide) (read_word _ _)
    fun q0 h text => ?_
  go_forget h [(400, 8, link)]
  x86_block text
  simp only [zero_add_word, down, a0]
  go_put user code h text 696 8 (q.key) rfl
  go_step text run [a7]
  go_put user code h text 720 8 (q.sig) rfl
  go_forget h [(400, 8, link)]
  go_wipe user code h text run 408 416 []
  go_wipe user code h text run 424 432 []
  go_wipe user code h text run 440 448 []
  go_wipe user code h text run 456 464 []
  go_step text run []
  go_wipe user code h text run 472 480 []
  go_wipe user code h text run 488 496 []
  go_wipe user code h text run 504 512 []
  go_wipe user code h text run 520 528 []
  go_step text run []
  go_wipe user code h text run 536 544 []
  go_wipe user code h text run 552 560 []
  go_wipe user code h text run 568 576 []
  go_wipe user code h text run 584 592 []
  go_step text run []
  go_wipe user code h text run 600 608 []
  go_wipe user code h text run 616 624 []
  go_wipe user code h text run 632 640 []
  go_wipe user code h text run 648 656 []
  go_step text run []
  go_wipe user code h text run 664 672 []
  go_wipe user code h text run 680 688 []
  go_wipe user code h text run 280 288 []
  go_wipe user code h text run 296 304 []
  go_wipe user code h text run 312 320 []
  go_wipe user code h text run 328 336 []
  go_wipe user code h text run 344 352 []
  go_wipe user code h text run 360 368 []
  go_wipe user code h text run 376 384 []
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, a0, a3, a1, a7, a6, a8, a9⟩

/-- The routine copies its record to the result, or leaves the result zero, and
returns. -/
theorem finish (h : Kept p H layout sp g depth I start first [(400, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64NewBaseSigVerifier)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 143) sp g s) {ok : Bool}
    (answer : decide (s.regs 0 = 0) = ok) :
    CheckedArrives p s fun u => Runs link (sp + word 408) g u ∧
      Kept p H layout sp g depth I start first [(400, 8, link)] cost u.mem ∧
      u.regs 0 = s.regs 0 ∧ u.regs 3 = (if ok then 0 else s.regs 3) ∧
      u.mem = Execute.constructorResult s.mem sp ok := by
  obtain ⟨t, path, pc, mem_, stack, thread, _, lo, hi, t0, t3⟩ :=
    Execute.buildObject (sp := sp) (code.now h.frame) code.1 run.pc run.stack
      (by simpa [word] using h.get user 0 696 (by decide))
      (by simpa [word] using h.grant user 0 696 (by decide)) run.low run.high
  rw [answer] at pc mem_
  have writes : Changes [(sp + word 168, 224), (sp + word 408, 288)] s.mem t.mem := by
    rw [mem_]
    exact (Changes.framed (Execute.localCopies_framed s.mem sp) (.head _)).trans
      (.framed (Execute.constructorResult_framed s.mem sp ok) (.tail _ (.head _)))
  have k := h.wrote (k := 0) (rs := [(168, 224), (408, 288)]) writes (Nat.zero_le _)
    (fun w mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact .inr ⟨_, .head _, .refl _⟩
      exact .inr ⟨_, .tail _ (.head _), .refl _⟩) (of_decide_eq_true rfl) (by decide)
  have here_ : s.pc.toNat < 2 ^ 47 := by
    rw [run.pc]
    decide
  have run : Runs (here + if ok then 494 else 352) sp g t :=
    ⟨pc, stack, thread.trans run.thread, lo, hi⟩
  refine arrives_bind ⟨here_, t, path, rfl⟩ fun u same => ?_
  subst same
  have ex := code.1
  have text := code.now k.frame
  dsimp only at text ex
  have link' : readLE t.mem (sp + 400#64) 8 = link := k.holds (400, 8, link) (by field_mem)
  refine from_pc run.pc ?_
  cases ok
  · go_step text run [link', t0, t3]
    exact ⟨k.get user 392 8 (by decide), k.get user 400 8 (by decide), canonical,
      ⟨rfl, rfl, run.thread, run.low, run.high⟩, k, trivial, trivial, mem_⟩
  go_step text run [link', t0, t3]
  exact ⟨k.get user 392 8 (by decide), k.get user 400 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, k, (of_decide_eq_true answer).symm, mem_⟩

/-- The result holds the tag and the fields of the record. -/
theorem copied {c : BaseVerify.Call} {method : UInt8} {m : Memory}
    (holds : Holds m sp (c.fields code' sig key method)) :
    readLE (Execute.constructorResult m sp true) (sp + word 408) 1 = 1 ∧
      Holds (Execute.constructorResult m sp true) (sp + word 408 + 8)
        (c.fields code' sig key method) := by
  obtain ⟨tag, same⟩ := Execute.constructorResult_filled m sp
  refine ⟨tag, fun f mem => ?_⟩
  rw [show sp + word 408 + 8 = sp + 416 by rw [word]; bv_decide]
  have wide (m : Memory) (a : Word) :
      readLE m a 4 = ((readLE m a 4).truncate 32).zeroExtend 64 := by
    simp only [readLE]
    bv_decide
  have value := holds f mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  iterate 12 exact (same.atOffset _ (by dsimp only; decide)).trans value
  refine (wide _ _).trans ?_
  change ((readLE _ (sp + 416 + 104) 4).truncate 32).zeroExtend 64 = _
  rw [same.method]
  exact (wide _ _).symm.trans value

end BtcLean.Impl.ISA.X86.SigParse.Construct
