import BtcLean.Impl.ISA.X86.EcdsaNeeds
import BtcLean.Impl.ISA.X86.EcdsaRecord
import BtcLean.Impl.ISA.X86.ExecuteEntry
import BtcLean.Impl.ISA.X86.GoBlocks

/-!
  # VerifySigCheck of btcd on x86-64

  The routine looks at the tag of the record and calls the ECDSA verifier with
  the three slices.

  Checked claims:
  * Every run from the entry with an ECDSA record returns the verdict.
-/

namespace BtcLean.Impl.ISA.X86.Ecdsa

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Ecdsa (Slice)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

namespace Check

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64VerifySigCheckBase

/-- The frame of the routine and its argument slot. -/
abbrev layout : Layout := ⟨80, 8⟩

variable {p : Permissions} {H : GoHeap} {sp g link a k kn kc e en ec q qn qc : Word}
  {depth cost : Nat} {I : Word → Prop} {start first : Memory} {s : State}

/-- The routine loads the slices and calls the verifier. -/
theorem invoke (h : Kept p H layout sp g depth I start first [(80, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64VerifySigCheck)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 80) g s) (at_ : s.regs 0 = a)
    (source : Source p H ⟨sp, depth, layout.top⟩ first a 104)
    (holds : Segwit.Holds first a (fields k kn kc e en ec q qn qc)) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first [(80, 8, link)] 0 m ∧
      Enters btcdAMD64ECDSAVerifyBase (here + 113) sp g m u ∧ u.regs 0 = k ∧ u.regs 3 = kn ∧
      u.regs 1 = kc ∧ u.regs 7 = e ∧ u.regs 6 = en ∧ u.regs 8 = ec ∧ u.regs 9 = q ∧
      u.regs 10 = qn ∧ u.regs 11 = qc := by
  have ex := code.1
  have text := code.now h.frame
  have guard := h.guard (k := 80) (by decide)
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [zero_add_word, run.stack, run.thread]
  refine ⟨user.read h.frame.guard.2.1, ?_⟩
  have low : (readLE s.mem (g + 16) 8).toNat < (sp + word 80).toNat := by
    rw [guard.2]
    omega
  erw [ite_eq_right (Execute.above low)]
  x86_block text
  have bp : sp + word 80 - 8 = sp + word 72 := by rw [word, word]; bv_decide
  have down : sp + word 72 - 72 = sp := by rw [word]; bv_decide
  simp only [run.stack, bp]
  refine h.put user code 72 8 (of_decide_eq_true rfl) (by decide) (read_word _ _)
    fun q0 h text => ?_
  x86_block text
  simp only [zero_add_word, down, at_]
  have tag : readLE q0 (a + 0) 1 = 0 := (h.load source 0 1 (by decide)).trans
    (holds (0, 1, 0) (.head _))
  rw [tag, ite_eq_left (by decide)]
  refine ⟨user.read (source.1.field 0 1 (by decide)), ?_⟩
  have v1 : readLE q0 (a + 8) 8 = k := (h.load source 8 8 (by decide)).trans
    (holds (8, 8, k) (by field_mem))
  have v2 : readLE q0 (a + 16) 8 = kn := (h.load source 16 8 (by decide)).trans
    (holds (16, 8, kn) (by field_mem))
  have v3 : readLE q0 (a + 24) 8 = kc := (h.load source 24 8 (by decide)).trans
    (holds (24, 8, kc) (by field_mem))
  have v4 : readLE q0 (a + 32) 8 = e := (h.load source 32 8 (by decide)).trans
    (holds (32, 8, e) (by field_mem))
  have v5 : readLE q0 (a + 40) 8 = en := (h.load source 40 8 (by decide)).trans
    (holds (40, 8, en) (by field_mem))
  have v6 : readLE q0 (a + 48) 8 = ec := (h.load source 48 8 (by decide)).trans
    (holds (48, 8, ec) (by field_mem))
  have v7 : readLE q0 (a + 80) 8 = q := (h.load source 80 8 (by decide)).trans
    (holds (80, 8, q) (by field_mem))
  have v8 : readLE q0 (a + 88) 8 = qn := (h.load source 88 8 (by decide)).trans
    (holds (88, 8, qn) (by field_mem))
  have v9 : readLE q0 (a + 96) 8 = qc := (h.load source 96 8 (by decide)).trans
    (holds (96, 8, qc) (by field_mem))
  go_forget h [(80, 8, link)]
  go_step text run [at_, v1, v2, v3, v4, v5, v6, v7, v8, v9]
  have may (off : Nat) (fits : off + 8 ≤ 104) := user.read (source.1.field off 8 fits)
  exact ⟨may 8 (by decide), may 16 (by decide), may 24 (by decide), may 32 (by decide),
    may 40 (by decide), may 48 (by decide), may 80 (by decide), may 88 (by decide),
    may 96 (by decide), h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

/-- The routine returns the verdict. -/
theorem leave (h : Kept p H layout sp g depth I start first [(80, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64VerifySigCheck)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 113) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 88) g u ∧ u.regs 0 = s.regs 0 ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have link' : readLE s.mem (sp + 80#64) 8 = link := h.holds (80, 8, link) (by field_mem)
  go_step text run [link']
  exact ⟨h.get user 72 8 (by decide), h.get user 80 8 (by decide), canonical, rfl, rfl,
    run.thread, run.low, run.high⟩

end Check

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth d fee : Nat} {I : Word → Prop}
  {start : Memory} {s : State} {a : Word} {key der msg : List UInt8}

/-- Every run of VerifySigCheck returns the verdict of the verifier. -/
theorem verifySigCheck_run
    (enter : GoEnter p H depth 16 Check.here btcdAMD64VerifySigCheck I start s)
    (needs : Needs p lib H d fee I start) (deep : 88 + d ≤ depth) (at_ : s.regs 0 = a)
    (record : Record p H ⟨s.regs 4, depth, 16⟩ s.mem a key der msg) (size : msg.length = 32)
    (few : key.length ≤ 520) (short : der.length < 520) (room : fee ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ (t.regs 0).truncate 8 = verdict key der msg ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 8)] fee s.mem t.mem) s := by
  have low : Check.layout.frame ≤ depth := (show 80 ≤ 88 + d by omega).trans deep
  have wide : 80 + (8 + d) ≤ depth := by omega
  have kept := Kept.opening (L := Check.layout) (d := 8 + d) enter wide (by decide)
  have top : s.regs 4 - word 80 + word 80 = s.regs 4 := BitVec.sub_add_cancel _ _
  have up : s.regs 4 - word 80 + word 88 = s.regs 4 + 8 := by rw [word, word]; bv_decide
  have run : Runs Check.here (s.regs 4 - word 80 + word 80) (s.regs 14) s := by
    rw [top]
    exact enter.run
  have record := record.within enter.frame wide (show Check.layout.top ≤ 80 + 16 by decide)
  obtain ⟨k, kn, kc, e, en, ec, q, qn, qc, holds, ks, es, qs⟩ := record.slices
  refine Served.block (Check.invoke kept needs.check needs.user (by omega) run at_ record.source
    holds) fun t ⟨m, h, at_, t0, t3, t1, t7, t6, t8, t9, t10, t11⟩ => ?_
  have h1 := h.entered at_ (by omega)
  have left := h1.effect.grown.room
  refine (needs.verifies key der msg t (at_.enter h.frame needs.verify le_rfl (by decide)
    (by decide)) (by rw [t0, t3, t1]; exact h1.slice_in at_ le_rfl (by decide) ks)
    (by rw [t7, t6, t8]; exact h1.slice_in at_ le_rfl (by decide) es)
    (by rw [t9, t10, t11]; exact h1.slice_in at_ le_rfl (by decide) qs) size few short
    (by omega)).bind fun u ⟨back, bit, effect⟩ => ?_
  have h2 := h.called at_ (by omega) effect (of_decide_eq_true rfl) (by decide)
  refine Served.block (Check.leave h2 needs.check needs.user enter.canonical (at_.back back))
    fun v ⟨run, v0, mem_⟩ => .done ⟨by rwa [up] at run, by rw [v0, bit], ?_⟩
  rw [mem_]
  simpa using Kept.close enter h2 low

end BtcLean.Impl.ISA.X86.Ecdsa
