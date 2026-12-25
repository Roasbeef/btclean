import BtcLean.Impl.ISA.X86.ExecuteConstructorBuild
import BtcLean.Impl.ISA.X86.GoBlocks
import BtcLean.Impl.ISA.X86.ParserInputs
import BtcLean.Impl.ISA.X86.SegwitObject
import BtcLean.Impl.ISA.X86.VerifierBlocks

/-!
  # The blocks of the two constructors of ECDSA verifiers on x86-64

  btcd has newBaseSigVerifier for a legacy script and newBaseSegwitSigVerifier
  for a version-zero witness program. The code is the same up to the tag of the
  result. A constructor clears its result, builds the record of a base verifier
  in its frame and copies the record to the result behind the tag. After an
  error the result is zero.

  Checked claims:
  * A constructor passes its own arguments on.
  * After success the result holds the tag of the constructor and the record.
-/

namespace BtcLean.Impl.ISA.X86.SigParse.Construct

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields Holds)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the constructor for a witness program or for a legacy
script. -/
def here (witness : Bool) : Word :=
  if witness then btcdAMD64NewBaseSegwitSigVerifierBase else btcdAMD64NewBaseSigVerifierBase

/-- The code of the constructor. -/
def text (witness : Bool) : Array (BitVec 8) :=
  if witness then btcdAMD64NewBaseSegwitSigVerifier else btcdAMD64NewBaseSigVerifier

/-- The tag of the verifier. -/
def tag (witness : Bool) : Word := if witness then 2 else 1

/-- The frame of the routine. Above it lie the result of 288 bytes and the
seven argument slots. -/
abbrev layout : Layout := ⟨400, 344⟩

variable {p : Permissions} {H : GoHeap} {sp g link : Word} {depth cost : Nat} {I : Word → Prop}
  {start first : Memory} {s : State} {q : Args} {sig key code' : List UInt8} {w : Bool}

/-- The routine clears the result and its own record and passes its arguments
on. -/
theorem begin (h : Kept p H layout sp g depth I start first [(400, 8, link)] 0 s.mem)
    (code : Linked p I start (here w, text w)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here w) (sp + word 400) g s) (args : q.At key sig s.regs) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first [(400, 8, link)] 0 m ∧
      Enters btcdAMD64ParseBaseSigVerifierBase (here w + 143) sp g m u ∧ q.At key sig u.regs := by
  obtain ⟨a0, a3, a1, a7, a6, a8, a9⟩ := args
  cases w <;> dsimp only [here, text, Bool.false_eq_true, ↓reduceIte] at code run ⊢
  all_goals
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
      ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, a0, a3, a1, a7, a6, a8,
      a9⟩

/-- The memory after the constructor. -/
def result (witness : Bool) (m : Memory) (sp : Word) (ok : Bool) : Memory :=
  if witness then Execute.segwitResult m sp ok else Execute.constructorResult m sp ok

/-- After the local copies only the result changes. -/
theorem result_framed (w : Bool) (m : Memory) (sp : Word) (ok : Bool) :
    Scan.Framed (Execute.localCopies m sp) (result w m sp ok) (sp + 408) 288 := by
  cases w
  · exact Execute.constructorResult_framed m sp ok
  exact Execute.segwitResult_framed m sp ok

/-- The constructor copies its record to the result, or leaves the result zero,
and returns. -/
theorem finish (h : Kept p H layout sp g depth I start first [(400, 8, link)] cost s.mem)
    (code : Linked p I start (here w, text w)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here w + 143) sp g s) {ok : Bool}
    (answer : decide (s.regs 0 = 0) = ok) :
    CheckedArrives p s fun u => Runs link (sp + word 408) g u ∧
      Kept p H layout sp g depth I start first [(400, 8, link)] cost u.mem ∧
      u.regs 0 = s.regs 0 ∧ u.regs 3 = (if ok then 0 else s.regs 3) ∧
      u.mem = result w s.mem sp ok := by
  have build : let ok := decide (s.regs 0 = 0)
      ∃ t, CheckedTrace p s t ∧ t.pc = here w + (if ok then 494 else 352) ∧
        t.mem = result w s.mem sp ok ∧ t.regs 4 = sp ∧ t.regs 14 = s.regs 14 ∧
        t.fsBase = s.fsBase ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
        t.regs 0 = s.regs 0 ∧ t.regs 3 = s.regs 3 := by
    have read : UserSpan p.readable sp 696 := by simpa [word] using h.get user 0 696 (by decide)
    have write : UserSpan p.writable sp 696 := by
      simpa [word] using h.grant user 0 696 (by decide)
    cases w
    · exact Execute.buildObject (code.now h.frame) code.1 run.pc run.stack read write run.low
        run.high
    exact Execute.buildSegwit (code.now h.frame) code.1 run.pc run.stack read write run.low
      run.high
  obtain ⟨t, path, pc, mem_, stack, thread, _, lo, hi, t0, t3⟩ := build
  rw [answer] at pc mem_
  have writes : Changes [(sp + word 168, 224), (sp + word 408, 288)] s.mem t.mem := by
    rw [mem_]
    exact (Changes.framed (Execute.localCopies_framed s.mem sp) (.head _)).trans
      (.framed (result_framed w s.mem sp ok) (.tail _ (.head _)))
  have k := h.wrote (k := 0) (rs := [(168, 224), (408, 288)]) writes (Nat.zero_le _)
    (fun w mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact .inr ⟨_, .head _, .refl _⟩
      exact .inr ⟨_, .tail _ (.head _), .refl _⟩) (of_decide_eq_true rfl) (by decide)
  have here_ : s.pc.toNat < 2 ^ 47 := by
    rw [run.pc]
    cases w <;> decide
  have run : Runs (here w + if ok then 494 else 352) sp g t :=
    ⟨pc, stack, thread.trans run.thread, lo, hi⟩
  refine arrives_bind ⟨here_, t, path, rfl⟩ fun u same => ?_
  subst same
  have link' : readLE t.mem (sp + 400#64) 8 = link := k.holds (400, 8, link) (by field_mem)
  cases w <;> dsimp only [here, text, Bool.false_eq_true, ↓reduceIte] at code run
  all_goals
    have ex := code.1
    have text := code.now k.frame
    dsimp only at text ex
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
    readLE (result w m sp true) (sp + word 408) 1 = tag w ∧
      Holds (result w m sp true) (sp + word 408 + 8) (c.fields code' sig key method) := by
  have filled : readLE (result w m sp true) (sp + 408) 1 = tag w ∧
      Execute.SameFields m (result w m sp true) sp (sp + 416) := by
    unfold result tag
    cases w <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact Execute.constructorResult_filled m sp
    exact Execute.segwitResult_filled m sp
  obtain ⟨tag, same⟩ := filled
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
