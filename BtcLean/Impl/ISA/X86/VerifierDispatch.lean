import BtcLean.Impl.ISA.X86.BaseVerifyRun

/-!
  # The verify method of btcd's tagged signature verifier on x86-64

  btcd keeps four kinds of signature verifiers in one tagged record. The tag 1
  selects the base verifier, whose record follows the tag.

  Checked claims:
  * With the tag 1 every run returns the ECDSA verdict over the legacy
    signature hash.
-/

namespace BtcLean.Impl.ISA.X86.SigVerify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.BaseVerify (Call Given Needs charge signed verify_run)

set_option maxRecDepth 32768

/-- The linked address of the method. -/
abbrev here : Word := btcdAMD64SigVerifierVerifyBase

/-- The frame of the method and its argument slot. -/
abbrev layout : Layout := ⟨24, 8⟩

section

variable {p : Permissions} {H : GoHeap} {sp g link ptr : Word} {depth cost : Nat}
  {I : Word → Prop} {start first : Memory} {s : State}

/-- The method passes the record after the tag on. -/
theorem invoke (h : Kept p H layout sp g depth I start first [(24, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64SigVerifierVerify)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 24) g s) (at_ : s.regs 0 = ptr)
    (source : Source p H ⟨sp, depth, layout.top⟩ first ptr 1) (tag : readLE first ptr 1 = 1) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first [(24, 8, link)] 0 m ∧
      Enters btcdAMD64BaseSigVerifierVerifyBase (here + 61) sp g m u ∧ u.regs 0 = ptr + 8 := by
  have ex := code.1
  have text := code.now h.frame
  have guard := h.guard (k := 24) (by decide)
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [zero_add_word, run.stack, run.thread]
  refine ⟨user.read h.frame.guard.2.1, ?_⟩
  have low : (readLE s.mem (g + 16) 8).toNat < (sp + word 24).toNat := by
    rw [guard.2]
    omega
  erw [ite_eq_right (Execute.above low)]
  x86_block text
  have bp : sp + word 24 - 8 = sp + word 16 := by rw [word, word]; bv_decide
  have down : sp + word 16 - 16 = sp := by rw [word]; bv_decide
  simp only [run.stack, bp]
  refine h.put user code 16 8 (of_decide_eq_true rfl) (by decide) (read_word _ _)
    fun q0 h text => ?_
  go_forget h [(24, 8, link)]
  have v1 : readLE q0 ptr 1 = 1 := by
    have same := h.load source 0 1 (by decide)
    rw [BitVec.add_zero] at same
    exact same.trans tag
  x86_block text
  simp only [zero_add_word, add_zero_word, down, at_, v1]
  refine ⟨user.read source.1, ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run []
  go_step text run [at_]
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩

/-- The method returns the verdict. -/
theorem leave (h : Kept p H layout sp g depth I start first [(24, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64SigVerifierVerify)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 61) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 32) g u ∧ u.regs 0 = s.regs 0 ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have link' : readLE s.mem (sp + 24#64) 8 = link := h.holds (24, 8, link) (by field_mem)
  go_step text run [link']
  exact ⟨h.get user 16 8 (by decide), h.get user 24 8 (by decide), canonical, rfl, rfl,
    run.thread, run.low, run.high⟩

end

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth d fee fee' index : Nat}
  {I : Word → Prop} {start : Memory} {s : State} {ptr : Word} {method : UInt8}
  {code sig key : List UInt8} {c : Call}

/-- Every run of the method on a base verifier returns the ECDSA verdict over
the legacy signature hash. -/
theorem sigVerify_run (enter : GoEnter p H depth 16 here btcdAMD64SigVerifierVerify I start s)
    (text : Linked p I start (here, btcdAMD64SigVerifierVerify))
    (needs : Needs p lib H d fee fee' I start) (deep : 192 + d ≤ depth) (at_ : s.regs 0 = ptr)
    (source : Source p H ⟨s.regs 4, depth, 16⟩ s.mem ptr 1) (tag : readLE s.mem ptr 1 = 1)
    (given : Given p H ⟨s.regs 4, depth, 16⟩ s.mem (ptr + 8) c code sig key method index)
    (room : charge H fee fee' c code sig s.mem ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      (t.regs 0).truncate 8 =
        Ecdsa.verdict key sig.dropLast (signed c code sig method index s.mem) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 8)]
        (charge H fee fee' c code sig s.mem) s.mem t.mem) s := by
  have user := needs.user
  have low : layout.frame ≤ depth := (show 24 ≤ 192 + d by omega).trans deep
  have wide : 24 + (168 + d) ≤ depth := by omega
  have some' : 8 ≤ 168 + d := by omega
  have kept := Kept.opening (L := layout) (d := 168 + d) enter wide (by decide)
  have top : s.regs 4 - word 24 + word 24 = s.regs 4 := BitVec.sub_add_cancel _ _
  have up : s.regs 4 - word 24 + word 32 = s.regs 4 + 8 := by rw [word, word]; bv_decide
  have run : Runs here (s.regs 4 - word 24 + word 24) (s.regs 14) s := by
    rw [top]
    exact enter.run
  have source' : Source p H ⟨s.regs 4 - word 24, 168 + d, layout.top⟩ s.mem ptr 1 :=
    source.callee enter.frame.held wide (show layout.top ≤ 24 + 16 by decide)
  have given' : Given p H ⟨s.regs 4 - word 24, 168 + d, layout.top⟩ s.mem (ptr + 8) c code sig
      key method index := given.within enter.frame wide (show layout.top ≤ 24 + 16 by decide)
  have close {l cost m} (h : Kept p H layout (s.regs 4 - word 24) (s.regs 14) (168 + d) I
      start s.mem l cost m) := Kept.close enter h low
  generalize s.regs 4 - word 24 = sp at *
  refine Served.block (invoke kept text user some' run at_ source' tag)
    fun t ⟨m, h, at', t0⟩ => ?_
  have k0 := h.entered at' some'
  have g0 := given'.after k0
  have calls : 8 + (160 + d) ≤ 168 + d := by omega
  have lent := g0.within (k := 8) (d := 160 + d) (top := 16) k0.frame calls
    (show 16 ≤ 8 + layout.top by decide)
  rw [show (StackArea.mk sp (168 + d) layout.top).callee 8 (160 + d) 16 =
    ⟨t.regs 4, 160 + d, 16⟩ from
      congrArg (fun b => (⟨b, 160 + d, 16⟩ : StackArea)) at'.1.stack.symm] at lent
  have same : ∀ x, Reads p H ⟨sp, 168 + d, layout.top⟩ s.mem x → t.mem x = s.mem x :=
    fun _ => k0.byte
  have cost : charge H fee fee' c code sig t.mem = charge H fee fee' c code sig s.mem := by
    rw [charge, charge, Legacy.charge, Legacy.charge,
      (Legacy.charge_kept (H := H) same given'.tx).2.2]
  have msg : signed c code sig method index t.mem = signed c code sig method index s.mem := by
    rw [signed, signed, given'.tx.body same]
  have left := k0.effect.grown.room
  refine (verify_run (at'.enter h.frame needs.code calls (by decide) (by decide)) needs le_rfl t0
    lent (by rw [cost]; omega)).bind fun u ⟨back, bit, effect⟩ => ?_
  rw [cost] at effect
  have h1 := h.called at' some' effect (of_decide_eq_true rfl) (by decide)
  refine Served.block (leave h1 text user enter.canonical (at'.back back))
    fun v ⟨run, v0, mem_⟩ => .done ⟨by rwa [up] at run, by rw [v0, bit, msg], ?_⟩
  rw [mem_]
  simpa using close h1

end BtcLean.Impl.ISA.X86.SigVerify
