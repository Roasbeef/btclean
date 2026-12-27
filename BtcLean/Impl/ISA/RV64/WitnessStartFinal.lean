import BtcLean.Impl.ISA.RV64.WitnessStartFinished
import BtcLean.Impl.ISA.RV64.WitnessStartGet
import BtcLean.Impl.ISA.RV64.WitnessStartRestacked
import BtcLean.Impl.ISA.RV64.WitnessStartStarted

/-!
  # The end of verifyWitnessProgram on RV64

  Checked claims:
  * `Stocked.ends`: after setStack the function checks the length of each item. It
    returns nil exactly if no item is too long.
  * `Restacked.ends`: the same with the list of scripts.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {A : Ask} {lib : Library} {q : ListSite} {J : Word → Prop} {script : List UInt8}
  {arr text : Word} {e depth fee turn copy cost capacity size : Nat} {rest front : List Item}
  {t : State} {post : State → Prop}

/-- The function checks the length of each item and returns. -/
theorem Stocked.ends (R : Stocked A J cost rest q.done t) (H : Settled A lib e depth fee)
    (call : CheckedArrives A.G.p t (Asks A t)) (even : A.link &&& ~~~1 = A.link)
    (pay : A.G.H.charge (24 * rest.length) ≤ copy) (items : A.items = front ++ rest)
    (few : rest.length ≤ A.G.rows) (rich : cost + copy + A.G.H.charge 24 ≤ A.G.H.room A.G.start)
    (good : ∀ u, (∀ x ∈ rest, x.bytes.length ≤ 520) →
      Finished A J (cost + copy) rest t.mem u → Served A.G.p lib post u)
    (bad : ∀ u, (∃ x ∈ rest, 520 < x.bytes.length) →
      Leaving A.G A.f A.rs (cost + copy + A.G.H.charge 24) A.link u → u.regs 10 ≠ 0 →
        Served A.G.p lib post u) :
    Served A.G.p lib post t := by
  refine R.gets H call few pay (R.site.phase.room (by omega))
    fun u S keep len read lined rows => ?_
  have code := S.site.code H.code
  obtain ⟨_, r, m⟩ := u
  obtain ⟨⟨pc, stack, thread, P⟩, count, main⟩ := S
  dsimp only at pc stack thread P count main keep len read lined rows code
  subst pc
  have W := H.witness.kept (J := A.G.I) fun x mem => ⟨mem, P.same x mem⟩
  rw [items] at W
  have W := W.below
  have low := (P.body (qs := []) nofun).low
  have wide : A.G.rows < 2 ^ 31 := P.stage.wide.2
  have known : ((0, A.link) : Nat × Word) ∈ A.words := .head _
  refine .block (measures code.self.2.2 code.self.1 read lined (by omega) stack ⟨rfl, len⟩
    rows.sizes ((Loop.lengths_all (P := (· < 2 ^ 63))).mpr fun x mem =>
      lt_of_le_of_lt (W.bytes x mem).2.2.1 (W.bytes x mem).2.2.2)) ?_
  rintro ⟨_, r1, m1⟩ ⟨sp, g, mem, ⟨pc, all⟩ | ⟨pc, some_⟩⟩
  · dsimp only at sp g mem pc
    subst pc m1
    have short := (Loop.lengths_all (P := (· ≤ 520))).mp all
    refine .block ((ending code.self.1).nil code.self.2.2 sp ?_ even low.1 low.2.2)
      fun v ⟨pc, sp2, g2, nil, mem⟩ => good v short ?_
    · have := P.words _ known
      rwa [show A.f + word 0 = A.f from BitVec.add_zero _] at this
    dsimp only at mem
    rw [← mem] at P count main W keep
    exact ⟨⟨pc, sp2, g2.trans (g.trans thread), P.spent⟩, nil, keep,
      fun x new => (P.stage.frame.safe x (.inr new)).live, count, few, main,
      fun x one => (W.bytes x one).short (short x one)⟩
  · dsimp only at sp g mem pc
    subst pc m1
    have long : ∃ x ∈ rest, 520 < x.bytes.length := by
      by_contra! none
      obtain ⟨j, lt, big⟩ := some_
      exact absurd ((Loop.lengths_all (P := (· ≤ 520))).mpr none j lt)
        (Nat.not_le.mpr big)
    exact (Site.fails ⟨rfl, sp, g.trans thread, P⟩ (by decide) code known even rfl
      (by simp [Ask.words, WitnessStart.kept])
        (P.room rich)).bind fun v ⟨leaves, nil⟩ =>
        bad v long leaves nil

/-- The same with the list of scripts. -/
theorem Restacked.ends (R : Restacked A J cost script arr capacity text size rest q.done t)
    (H : Settled A lib e depth fee) (call : CheckedArrives A.G.p t (Asks A t))
    (even : A.link &&& ~~~1 = A.link) (pay : A.G.H.charge (24 * rest.length) ≤ copy)
    (items : A.items = front ++ rest) (few : rest.length ≤ A.G.rows)
    (rich : cost + copy + A.G.H.charge 24 ≤ A.G.H.room A.G.start)
    (good : ∀ u, (∀ x ∈ rest, x.bytes.length ≤ 520) →
      Started A J (cost + copy) script arr capacity text size rest u → Served A.G.p lib post u)
    (bad : ∀ u, (∃ x ∈ rest, 520 < x.bytes.length) →
      Leaving A.G A.f A.rs (cost + copy + A.G.H.charge 24) A.link u → u.regs 10 ≠ 0 →
        Served A.G.p lib post u) :
    Served A.G.p lib post t :=
  R.toStocked.ends H call even pay items few rich (fun u short F => good u short {
    leaves := F.leaves
    nil := F.nil
    same := fun x mem => (F.same x (.inl mem)).trans (R.site.phase.same x mem)
    fresh := R.fresh
    live := F.live
    listed := R.listed.kept fun x mem => ⟨mem, F.same x mem⟩
    stack := F.stack }) bad

end BtcLean.Impl.ISA.RV64.WitnessStart
