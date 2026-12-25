import BtcLean.Impl.ISA.RV64.WitnessStartChoose
import BtcLean.Impl.ISA.RV64.WitnessStartCode

/-!
  # verifyWitnessProgram for a key hash on RV64

  Checked claims:
  * `keyed`: for a program of 20 bytes and two witness items the function builds the key
    hash script, and the parser accepts it.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (payCost payRun)

set_option maxRecDepth 100000

variable {A : Ask} {lib : Library} {e depth fee turn copy : Nat} {t : State}
  {post : State → Prop}

/-- The function calls the builder of the key hash script. -/
private theorem pays (H : Asked A lib e depth fee turn copy)
    (S : A.At (fun _ => False) A.own 0 A.words 52 t) (self : t.regs 10 = A.G.vm)
    (count : t.regs 12 = 2) (size : A.program.length = 20)
    (next : ∀ u K, Phase A.G K A.f A.d 384 32 A.own A.own A.G.start (payCost A.G.H) A.words u.mem →
      u.pc = verify + word 100 → u.regs 2 = A.f → u.regs 27 = A.G.g → u.regs 11 = 25 →
      u.regs 12 = 32 → u.regs 13 = 0 →
      (Span (Seen A.G.p fun x => A.G.I x ∨ K x) (u.regs 10) 25 ∧
        ∀ i (h : i < (Script.payToPubKeyHashScript A.program).length),
          u.mem (u.regs 10 + word i) = (Script.payToPubKeyHashScript A.program)[i].toBitVec) →
      Served A.G.p lib post u) : Served A.G.p lib post t := by
  have code := S.code H.code
  obtain ⟨_, r, m⟩ := t
  obtain ⟨pc, stack, thread, P⟩ := S
  dsimp only at pc stack thread P self count code
  subst pc
  have b := P.body (qs := []) nofun
  have known : Known A.G.p m A.G.vm A.prog 20 := size ▸ (H.now P A.own_rs).1
  refine .block (asksKey code.self.1 code.self.2.2 self count known) ?_
  rintro ⟨_, r1, m1⟩ ⟨pc, link, sp, g, a10, a11, a12, mem⟩
  dsimp only at pc link sp g a10 a11 a12 mem
  subst pc m1
  have fr : GoFrame A.G.p A.G.H ⟨r1 2, A.d, 16⟩ (r1 27) (fun x => A.G.I x ∨ False) m m := by
    rw [sp, g, stack, thread]
    exact (b.stage.frame.enter (d := A.d) (top := 16) le_rfl (by dsimp only; decide)).rebase
  have program : Span A.G.I A.prog 20 ∧ Span A.G.p.readable A.prog 20 := by
    have := H.program.1
    rw [size] at this
    exact ⟨this.mono fun _ s => s.2, this.mono fun _ s => s.1⟩
  have pay : payCost A.G.H ≤ A.G.H.room m := P.room (by
    have := H.rich
    omega)
  refine (payRun (digest := A.program) (s := ⟨_, r1, m⟩) code.pay rfl fr (H.cached m pay) H.deep.2.1
    (by dsimp only; rw [link]; decide) a11 size (by dsimp only; rw [a10]; exact
      ⟨program.1.mono fun _ => .inl, program.2⟩) (by
      dsimp only
      rw [a10]
      exact fun i lt => (P.same _ (program.1.2 i (by omega))).trans (H.program.2 i lt)) pay).bind
    fun u ⟨back, b11, b12, b13, ⟨read, write, free, live⟩, held, effect⟩ => ?_
  dsimp only at back free effect
  rw [sp, stack] at effect
  have c := b.step (o := 8) (n := 8) (rs := []) ⟨effect.grown, effect.kept⟩ rfl (by decide)
    (by decide)
  rw [Nat.zero_add] at c
  have Q := P.close (K := Hits (u.regs 10, 32)) (mine := []) c (by decide) nofun (fun x hit => by
      obtain ⟨i, lt, rfl⟩ := hit.offset
      exact live i lt) (fun x hit => by
      obtain ⟨i, lt, rfl⟩ := hit.offset
      exact free i lt) nofun .nil (fun _ _ _ _ => nofun)
  simp only [false_or, Nat.zero_add, List.nil_append] at Q
  exact next u _ Q (back.1.trans link) (back.2.1.trans (sp.trans stack))
    (back.2.2.trans (g.trans thread)) b11 b12 b13
    ⟨⟨by have := read.1; omega, fun i lt => ⟨read.2 i (by omega), .inr (hits_offset (by omega))⟩⟩,
      held⟩

/-- A program of 20 bytes and two items give the key hash script. -/
theorem keyed (H : Asked A lib e depth fee turn copy)
    (S : A.At (fun _ => False) A.own 0 A.words 52 t) (self : t.regs 10 = A.G.vm)
    (count : t.regs 12 = 2) (size : A.program.length = 20)
    (next : ∀ u J text, Chosen A keySite J (payCost A.G.H + turn)
      (Script.payToPubKeyHashScript A.program) text 32 u → Served A.G.p lib post u) :
    Served A.G.p lib post t := by
  refine pays H S self count size fun u K P pc sp g a11 a12 a13 bytes => ?_
  have long := Spend.keyHashLength size
  have code := H.code K u.mem P.same
  have K1 := H.now P A.own_rs
  have b := P.body (qs := []) nofun
  have low := b.low
  obtain ⟨_, r, m⟩ := u
  dsimp only at P pc sp g a11 a12 a13 bytes code K1 low
  subst pc
  have away : DisjointRead A.f 432 (A.G.vm + 80) 2 := by
    have := P.stage.frame.apart (b := A.G.vm + 80) (n := 2) (H.version.1.mono fun _ => .inl)
      (off := 0) (k := 432) (by dsimp only; decide)
    rwa [show A.f + word 0 = A.f from BitVec.add_zero _] at this
  refine .block (parsesKey code.self.1 code.self.2.2 sp low.1 low.2.1 low.2.2
    (P.words (392, A.G.vm) (by simp [Ask.words, WitnessStart.kept])) K1.1.1 K1.1.2.1 away K1.2 rfl
    a11 a12 a13) ?_
  rintro ⟨_, r1, m1⟩ ⟨pc, link, sp1, g1, b10, b11, b12, b13, mem⟩
  dsimp only at pc link sp1 g1 b10 b11 b12 b13 mem
  subst pc
  have writes : Changes [(A.f + word 0, 384)] m m1 := by
    rw [mem]
    exact Segwit.puts_changes (parts := [(0, 384)]) (by simp [Segwit.covers])
  have Q : Phase A.G K A.f A.d 384 32 A.own A.own A.G.start (payCost A.G.H)
      (A.chosen keySite (Script.payToPubKeyHashScript A.program) (r 10) 32) m1 := by
    refine P.local_ writes ?_
    rw [mem, Ask.chosen, long]
    exact P.words.puts rfl
  have keep := P.local_kept writes
  refine chooses H (.inl rfl) Q link sp1 (g1.trans g) ⟨b10, b11, by rw [b12, long]; rfl, b13⟩ ?_
    (by rw [long]; decide) (by rw [long]; decide) (by have := H.rich; omega)
    (fun u _ C => next u K _ C) fun u no => absurd (Spend.keyHashParses size) no
  refine ⟨?_, fun i lt => ((keep _ (bytes.1.2 i (by omega)).2).2).trans (bytes.2 i lt)⟩
  rw [long]
  exact bytes.1

end BtcLean.Impl.ISA.RV64.WitnessStart
