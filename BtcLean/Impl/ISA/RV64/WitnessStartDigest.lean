import BtcLean.Impl.ISA.RV64.HashRoutines
import BtcLean.Impl.ISA.RV64.WitnessStartChosen
import BtcLean.Impl.ISA.RV64.WitnessStartCode

/-!
  # verifyWitnessProgram hashes the witness script on RV64

  Checked claims:
  * `digests`: for a program of 32 bytes the function keeps the last item of the
    witness in its frame and gets its SHA-256 digest.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {A : Ask} {lib : Library} {e depth fee turn copy : Nat} {t : State} {x : Item}
  {rest : List Item} {post : State → Prop}

/-- The last item is still in place. -/
theorem loose_start (H : Asked A lib e depth fee turn copy) {m : Memory}
    (same : ∀ x, A.G.I x → m x = A.G.start x) (items : A.items = x :: rest) :
    Loop.Loose x A.G.p A.G.I m := by
  have W := H.witness.kept (J := A.G.I) (heap := m) fun x mem => ⟨mem, same x mem⟩
  rw [items] at W
  exact W.bytes x (.head _)

/-- The function gets the digest of the last item. -/
theorem digests (H : Asked A lib e depth fee turn copy)
    (S : A.At (fun _ => False) A.own 0 A.words 52 t)
    (args : t.regs 10 = A.G.vm ∧ t.regs 11 = A.wit ∧ t.regs 12 = word A.items.length)
    (size : A.program.length = 32) (items : A.items = x :: rest) (short : x.bytes.length ≤ 10000)
    (next : ∀ u, A.At (fun _ => False) A.own 0 (A.chosen hashSite x.bytes x.ptr x.cap) 418 u →
      (∀ i < 32, u.mem (A.f + word 8 + word i) = ((Sha256.sha256 x.bytes).getD i 0).toBitVec) →
      Served A.G.p lib post u) : Served A.G.p lib post t := by
  have code := S.code H.code
  obtain ⟨_, r, m⟩ := t
  obtain ⟨pc, stack, thread, P⟩ := S
  dsimp only at pc stack thread P args code
  subst pc
  obtain ⟨self, list, count⟩ := args
  have b := P.body (qs := []) nofun
  have W := H.witness.kept (J := A.G.I) (heap := m) fun x mem => ⟨mem, P.same x mem⟩
  have few := H.few
  rw [items] at W few count
  rw [List.length_cons] at few count
  have row : Span A.G.I (StackPush.slot A.wit rest.length) 24 ∧
      Span A.G.p.readable (StackPush.slot A.wit rest.length) 24 := by
    have := W.table.field (24 * rest.length) 24 (by rw [List.length_cons]; omega)
    exact ⟨this.mono fun _ s => s.2, this.mono fun _ s => s.1⟩
  have away : DisjointRead A.f 432 (StackPush.slot A.wit rest.length) 24 := by
    have := P.stage.frame.apart (row.1.mono fun _ => .inl) (off := 0) (k := 432)
      (by dsimp only; decide)
    rwa [show A.f + word 0 = A.f from BitVec.add_zero _] at this
  have lined : (StackPush.slot A.wit rest.length).toNat % 8 = 0 := by
    have := W.lined
    rw [StackPush.slot, BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  refine .block (asksHash code.self.1 code.self.2.2 self list count (by omega)
    (size ▸ (H.now P A.own_rs).1) row.2 lined W.rows.1 short stack b.low.2.1 b.low.2.2 away) ?_
  rintro ⟨_, r1, m1⟩ ⟨pc, link, sp, g, a10, a11, a12, mem⟩
  dsimp only at pc link sp g a10 a11 a12 mem
  subst pc
  have writes : Changes [(A.f + word 0, 384)] m m1 := by
    rw [mem]
    exact Segwit.puts_changes (parts := [(0, 384)]) (by simp [Segwit.covers])
  have Q : Phase A.G (fun _ => False) A.f A.d 384 32 A.own A.own A.G.start 0
      (A.chosen hashSite x.bytes x.ptr x.cap) m1 := by
    refine P.local_ writes ?_
    rw [mem]
    exact P.words.puts rfl
  have code1 := H.code (fun _ => False) m1 Q.same
  have c := Q.body (qs := []) nofun
  have item1 : Loop.Loose x A.G.p A.G.I m1 := loose_start H Q.same items
  refine .block (Digest.sha256_jump code1.shaJump.2.2 code1.shaJump.1) ?_
  rintro ⟨_, r2, m2⟩ ⟨pc, regs, mem2⟩
  dsimp only at pc regs mem2
  subst pc m2
  have sp2 : r2 2 = A.f := (regs 2 (by decide)).trans sp
  have g2 : r2 27 = A.G.g := (regs 27 (by decide)).trans (g.trans thread)
  have link2 : r2 1 = verify + word 418 := (regs 1 (by decide)).trans link
  have b10 : r2 10 = x.ptr := (regs 10 (by decide)).trans a10
  have b11 : r2 11 = word x.bytes.length := (regs 11 (by decide)).trans a11
  have b12 : r2 12 = word x.cap := (regs 12 (by decide)).trans a12
  have fr : GoFrame A.G.p A.G.H ⟨A.f, depth, 64⟩ A.G.g (fun x => A.G.I x ∨ False) m1 m1 :=
    (c.stage.frame.enter (d := depth) (top := 64) H.deep.2.2 (by dsimp only; decide)).rebase
  refine (code1.sha.single (fun x => A.G.I x ∨ False) m1 x.bytes ⟨_, r2, m1⟩
    ⟨rfl, code1.shaCode.2.2, by dsimp only; rw [link2]; decide, by
      dsimp only
      rw [sp2, g2]
      exact fr⟩ (by omega) b11 (by
      dsimp only
      rw [b12, word, BitVec.toNat_ofNat]
      have := item1.2.2
      omega) (by
      dsimp only
      rw [b12, word, BitVec.toNat_ofNat]
      have := item1.2.2
      omega) (by
      dsimp only
      rw [sp2, b10]
      exact .input fr (item1.1.mono fun _ s => s.1) (item1.1.mono fun _ s => .inl s.2)) (by
      dsimp only
      rw [b10]
      exact ShaReply.reads b11 (by omega) item1.2.1)).run fun u ⟨back, digest, effect⟩ => ?_
  dsimp only at back digest effect
  rw [sp2] at digest effect
  have d := c.step (o := 8) (n := 56) (rs := []) ⟨effect.grown, effect.kept⟩ rfl (by decide)
    (by decide)
  have R := Q.close (K := fun _ => False) (mine := []) d (by decide) nofun
    nofun nofun nofun .nil (fun _ _ _ _ => nofun)
  simp only [or_false, List.nil_append] at R
  exact next u ⟨back.1.trans link2, back.2.1.trans sp2, back.2.2.trans g2, R⟩
    (Digest.digest_bytes digest (Sha256.sha256_length _))

end BtcLean.Impl.ISA.RV64.WitnessStart
