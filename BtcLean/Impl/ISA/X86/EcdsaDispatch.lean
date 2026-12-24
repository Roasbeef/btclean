import BtcLean.Impl.ISA.X86.EcdsaCheck

/-!
  # CheckSignature of btcd on x86-64

  The base verifier passes the signature cache of the engine and the record.
  Without a cache the routine calls VerifySigCheck.

  Checked claims:
  * Every run from the entry without a cache returns the verdict.
-/

namespace BtcLean.Impl.ISA.X86.Ecdsa

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

namespace Dispatch

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64CheckSignatureBase

/-- The frame of the routine and its two argument slots. -/
abbrev layout : Layout := ⟨24, 16⟩

variable {p : Permissions} {H : GoHeap} {sp g link : Word} {depth cost : Nat} {I : Word → Prop}
  {start first : Memory} {s : State}

/-- The routine passes the record on. -/
theorem invoke (h : Kept p H layout sp g depth I start first [(24, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64CheckSignature)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 24) g s) (cache : s.regs 0 = 0) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first [(24, 8, link)] 0 m ∧
      Enters btcdAMD64VerifySigCheckBase (here + 38) sp g m u ∧ u.regs 0 = s.regs 3 := by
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
  x86_block text
  simp only [down, cache]
  rw [ite_eq_left (by decide)]
  go_forget h [(24, 8, link)]
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩

/-- The routine returns the verdict. -/
theorem leave (h : Kept p H layout sp g depth I start first [(24, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64CheckSignature)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 38) sp g s) :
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

end Dispatch

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth d fee : Nat} {I : Word → Prop}
  {start : Memory} {s : State} {a : Word} {key der msg : List UInt8}

/-- Every run of CheckSignature without a cache returns the verdict. -/
theorem checkSignature_run
    (enter : GoEnter p H depth 24 Dispatch.here btcdAMD64CheckSignature I start s)
    (needs : Needs p lib H d fee I start) (deep : 120 + d ≤ depth) (cache : s.regs 0 = 0)
    (at_ : s.regs 3 = a) (record : Record p H ⟨s.regs 4, depth, 24⟩ s.mem a key der msg)
    (size : msg.length = 32) (few : key.length ≤ 520) (short : der.length < 520)
    (room : fee ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ (t.regs 0).truncate 8 = verdict key der msg ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 16)] fee s.mem t.mem) s := by
  have low : Dispatch.layout.frame ≤ depth := (show 24 ≤ 120 + d by omega).trans deep
  have wide : 24 + (96 + d) ≤ depth := by omega
  have kept := Kept.opening (L := Dispatch.layout) (d := 96 + d) enter wide (by decide)
  have top : s.regs 4 - word 24 + word 24 = s.regs 4 := BitVec.sub_add_cancel _ _
  have up : s.regs 4 - word 24 + word 32 = s.regs 4 + 8 := by rw [word, word]; bv_decide
  have run : Runs Dispatch.here (s.regs 4 - word 24 + word 24) (s.regs 14) s := by
    rw [top]
    exact enter.run
  have record := record.within enter.frame wide (show Dispatch.layout.top ≤ 24 + 24 by decide)
  refine Served.block (Dispatch.invoke kept needs.dispatch needs.user (by omega) run cache)
    fun t ⟨m, h, at', t0⟩ => ?_
  have h1 := h.entered at' (by omega)
  have left := h1.effect.grown.room
  refine (verifySigCheck_run (at'.enter h.frame needs.check (d := 88 + d) (by omega) (by decide)
    (by decide)) needs le_rfl (t0.trans at_) (record.callee h1 at' (by omega) (by decide)) size few
    short (by omega)).bind fun u ⟨back, bit, effect⟩ => ?_
  have h2 := h.called at' (by omega) effect (of_decide_eq_true rfl) (by decide)
  refine Served.block (Dispatch.leave h2 needs.dispatch needs.user enter.canonical (at'.back back))
    fun v ⟨run, v0, mem_⟩ => .done ⟨by rwa [up] at run, by rw [v0, bit], ?_⟩
  rw [mem_]
  simpa using Kept.close enter h2 low

end BtcLean.Impl.ISA.X86.Ecdsa
