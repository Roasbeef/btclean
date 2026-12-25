import BtcLean.Impl.ISA.RV64.LeafCommitRun
import BtcLean.Impl.ISA.RV64.WitnessStartChosen
import BtcLean.Impl.ISA.RV64.WitnessStartHash

/-!
  # verifyWitnessProgram compares the digest with the program on RV64

  Checked claims:
  * `compared`: the function goes on exactly if the digest is the program. Otherwise
    it goes to an error block.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.RV64.Execute (memEqualAny SameBytes)
open BtcLean.Impl.ISA.RV64.Taproot (hopEqual)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {A : Ask} {lib : Library} {e depth fee turn copy : Nat} {t : State}
  {script digest : List UInt8} {text : Word} {size : Nat} {post : State → Prop}

/-- The digest decides about the way. -/
theorem compared (H : Asked A lib e depth fee turn copy)
    (S : A.At (fun _ => False) A.own 0 (A.chosen hashSite script text size) 418 t)
    (long : digest.length = 32) (length : A.program.length = 32)
    (bytes : ∀ i < 32, t.mem (A.f + word 8 + word i) = (digest.getD i 0).toBitVec) :
    CheckedArrives A.G.p t fun u =>
      (digest = A.program ∧
        A.At (fun _ => False) A.own 0 (A.chosen hashSite script text size) 672 u) ∨
      (digest ≠ A.program ∧
        A.At (fun _ => False) A.own 0 (A.chosen hashSite script text size) 620 u) := by
  have code := S.code H.code
  obtain ⟨_, r, m⟩ := t
  obtain ⟨pc, stack, thread, P⟩ := S
  dsimp only at pc stack thread P bytes code
  subst pc
  have low := (P.body (qs := []) nofun).low
  have away : DisjointRead A.f 432 (A.G.vm + 384) 32 := by
    have := P.stage.frame.apart (H.fields.mono fun _ => .inl) (off := 0) (k := 432)
      (by dsimp only; decide)
    rwa [show A.f + word 0 = A.f from BitVec.add_zero _] at this
  refine (compares code.self.1 code.self.2.2 stack low.1 low.2.1 low.2.2
    (P.words (392, A.G.vm) (by simp [Ask.chosen, Ask.words, WitnessStart.kept]))
    (length ▸ (H.now P.same).1) away).next ?_
  rintro ⟨_, r1, m1⟩ ⟨pc, link, sp, g, a10, a11, a12, writes, copied⟩
  dsimp only at pc link sp g a10 a11 a12 writes copied
  subst pc
  have wide : Changes [(A.f + word 0, 384)] m m1 := fun x off => writes x fun r mem => by
    have far := off _ (.head _)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact Inside.outside (q := (A.f + word 0, 384)) ⟨304, by simp [word], by
        dsimp only; decide⟩ far
    · exact Inside.outside (q := (A.f + word 0, 384)) ⟨114, by simp [word], by
        dsimp only; decide⟩ far
  have Q : Phase A.G (fun _ => False) A.f A.d 384 32 A.own A.own A.G.start 0
      (A.chosen hashSite script text size) m1 := by
    refine P.local_ wide fun w mem => (writes.read ?_).trans (P.words w mem)
    have place : (w.1 + 8 ≤ 114 ∨ 146 ≤ w.1) ∧ (w.1 + 8 ≤ 304 ∨ 336 ≤ w.1) ∧ w.1 + 8 ≤ 432 := by
      revert w
      simp [Ask.chosen, Ask.words, WitnessStart.kept, hashSite]
    intro r one
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · exact Segwit.gap_disjoint (by omega) (by omega) (by omega)
    · exact Segwit.gap_disjoint (by omega) (by omega) (by omega)
  have code1 := H.code (fun _ => False) m1 Q.same
  have low1 := (Q.body (qs := []) nofun).low
  refine (hopEqual code1.equalJump m1 r1 fun _ _ => rfl).next ?_
  rintro ⟨_, r2, m2⟩ ⟨pc, regs, mem2⟩
  dsimp only at pc regs mem2
  subst pc m2
  have sp2 : r2 2 = A.f := (regs 2 (by decide)).trans sp
  have g2 : r2 27 = A.G.g := (regs 27 (by decide)).trans (g.trans thread)
  have link2 : r2 1 = verify + word 612 := (regs 1 (by decide)).trans link
  have program : Span (Multisig.Seen A.G.p A.G.I) A.prog 32 := length ▸ H.program.1
  have flag := code1.scalar
  refine (memEqualAny code1.equal.2.2 code1.equal.1 (n := 32) (by decide)
    (low1.1.field 114 32 (by decide)) (program.mono fun _ s => s.1)
    (by simpa using (flag.1.2 0 (by decide)).1) flag.2 ((regs 10 (by decide)).trans a10)
    ((regs 11 (by decide)).trans a11) ((regs 12 (by decide)).trans a12)
    (by rw [link2]; decide)).arrives.next ?_
  rintro ⟨_, r3, m3⟩ ⟨pc, sp3, g3, mem3, bit, same⟩
  dsimp only at pc sp3 g3 mem3 bit same
  rw [link2] at pc
  subst pc m3
  have iff : r3 10 = 1 ↔ digest = A.program := by
    refine same.trans ⟨fun all => List.ext_getElem (long.trans length.symm) fun i one two => ?_,
      fun eq i lt => ?_⟩
    · have lt : i < 32 := long ▸ one
      have now := (bytes i lt).symm.trans ((copied i lt).symm.trans ((all i lt).trans
        ((Q.same _ (program.2 i lt).2).trans (H.program.2 i two))))
      rw [List.getD_eq_getElem _ _ one] at now
      exact UInt8.toBitVec_inj.mp now
    · have two : i < A.program.length := length ▸ lt
      refine (copied i lt).trans ((bytes i lt).trans (Eq.trans ?_
        ((Q.same _ (program.2 i lt).2).trans (H.program.2 i two)).symm))
      rw [eq, List.getD_eq_getElem _ _ two]
  refine (matched code1.self.1 code1.self.2.2 bit iff).next ?_
  rintro ⟨_, r4, m4⟩ ⟨way, sp4, g4, mem4⟩
  dsimp only at way sp4 g4 mem4
  subst m4
  exact ⟨_, .refl, way.imp (fun ⟨yes, pc⟩ => ⟨yes, pc, sp4.trans (sp3.trans sp2),
    g4.trans (g3.trans g2), Q⟩) fun ⟨no, pc⟩ => ⟨no, pc, sp4.trans (sp3.trans sp2),
    g4.trans (g3.trans g2), Q⟩⟩

end BtcLean.Impl.ISA.RV64.WitnessStart
