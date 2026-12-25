import BtcLean.Impl.ISA.RV64.WitnessStartChoose
import BtcLean.Impl.ISA.RV64.WitnessStartCompared
import BtcLean.Impl.ISA.RV64.WitnessStartDigest

/-!
  # verifyWitnessProgram for a script hash on RV64

  Checked claims:
  * `hashed`: for a program of 32 bytes the function goes on exactly if the last item of
    the witness has this hash and parses.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {A : Ask} {lib : Library} {e depth fee turn copy : Nat} {t : State} {x : Item}
  {rest : List Item} {post : State → Prop}

/-- A program of 32 bytes and a last item that is not too long. -/
theorem hashed (H : Asked A lib e depth fee turn copy)
    (S : A.At (fun _ => False) A.own 0 A.words 52 t)
    (args : t.regs 10 = A.G.vm ∧ t.regs 11 = A.wit ∧ t.regs 12 = word A.items.length)
    (size : A.program.length = 32) (items : A.items = x :: rest) (short : x.bytes.length ≤ 10000)
    (good : ∀ u, Sha256.sha256 x.bytes = A.program → Spend.Parses x.bytes →
      Chosen A hashSite (fun _ => False) turn x.bytes x.ptr x.cap u → Served A.G.p lib post u)
    (bad : ∀ u, (Sha256.sha256 x.bytes = A.program → ¬Spend.Parses x.bytes) →
      Leaving A.G A.f A.own turn A.link u → u.regs 10 ≠ 0 → Served A.G.p lib post u) :
    Served A.G.p lib post t := by
  have rich := H.rich
  have charge : A.G.H.charge 24 ≤ turn :=
    (Nat.le_add_left _ _).trans (H.turns 0 (Nat.zero_le _))
  refine digests H S args size items short fun u S bytes => ?_
  refine .block (compared H S (Sha256.sha256_length _) size bytes) ?_
  rintro v (⟨yes, S⟩ | ⟨no, S⟩)
  · have code := S.code H.code
    obtain ⟨_, r, m⟩ := v
    obtain ⟨pc, stack, thread, P⟩ := S
    dsimp only at pc stack thread P code
    subst pc
    have low := (P.body (qs := []) nofun).low
    have K := H.now P A.own_rs
    have item := loose_start H P.same items
    refine .block (parsesHash code.self.1 code.self.2.2 stack low.1 low.2.2
      (P.words (392, A.G.vm) (by simp [Ask.chosen, Ask.words, WitnessStart.kept])) K.1.1 K.1.2.1 K.2
      (P.words (232, x.ptr) (by simp [Ask.chosen, hashSite]))
      (P.words (160, word x.bytes.length) (by simp [Ask.chosen, hashSite]))
      (P.words (176, word x.cap) (by simp [Ask.chosen, hashSite]))) ?_
    rintro ⟨_, r1, m1⟩ ⟨pc, link, sp1, g1, b10, b11, b12, b13, mem⟩
    dsimp only at pc link sp1 g1 b10 b11 b12 b13 mem
    subst pc m1
    refine chooses H (.inr rfl) P link sp1 (g1.trans thread) ⟨b10, b11, b12, b13⟩
      ⟨item.1.mono fun _ s => ⟨s.1, .inl s.2⟩, item.2.1⟩ item.2.2 short (by omega) ?_ ?_
    · rw [Nat.zero_add]
      exact fun u parses C => good u yes parses C
    · rw [Nat.zero_add]
      exact fun u parses L => bad u (fun _ => parses) L
  · refine (S.fails (by decide) (S.code H.code) (by simp [Ask.chosen, Ask.words, WitnessStart.kept])
      H.even rfl (by simp [Ask.chosen, Ask.words, WitnessStart.kept, hashSite])
      (S.phase.room (by omega))).bind fun u ⟨leaves, some_⟩ =>
        bad u (fun yes => absurd yes no) ?_ some_
    obtain ⟨pc, sp, g, spent⟩ := leaves
    exact ⟨pc, sp, g, spent.wider (fun _ h => h) (by omega)⟩

end BtcLean.Impl.ISA.RV64.WitnessStart
