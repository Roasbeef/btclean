import BtcLean.Impl.ISA.RV64.LoopExit
import BtcLean.Impl.ISA.RV64.LoopOutput

/-!
  # The redeem script of a P2SH input on RV64

  The engine has the redeem script and the items below it. The redeem script may
  be empty.

  Checked claims:
  * The loop returns nil if and only if the redeem script accepts these items.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {w : Turn} {link : Word} {S : Scripts} {m : Memory} {t : State}
  {x : Item} {rest : List Item} {spare : Nat}

/-- The loop runs the redeem script and returns the verdict of the rule. -/
theorem Resumed.exits (h : Resumed j w link x rest spare m t)
    (N : ∀ arr, arr.toNat % 8 = 0 → StepNeeds (Job.redeem j arr x) lib) (T : TurnNeeds j lib S)
    (C : ∀ v m, j.extra v.I m → CheckCode (ground j v m) lib) (top : 48 ≤ w.a.top)
    (plain : readLE m (j.pl.vm + 392) 8 = 0) (keep : 3 * j.H.charge 24 ≤ spare) :
    Served j.p lib
      (Exited j w link (Accepted (evalList j.ctx [x.bytes] (rest.map Item.bytes))) m) t := by
  obtain ⟨ready, ⟨none, room, halted⟩ | ⟨arr, lined, some, round, cost, turn⟩⟩ := h
  · obtain ⟨_, turn⟩ := halted.spent
    have kept := (ready.stretch (turn_spent (w := w) turn)).1
    have others := (ready.turn_kept turn).2
    refine (halted.leaves (clean := false) T.loop C top ?_ (by omega)
      fun heap one two => ?_).bind fun u L => ?_
    · have := T.deep
      have : j.need + 256 ≤ w.a.depth := ready.area.1
      omega
    · exact rules_base ready.holds.engine
        (fun x mem => (one x mem).trans (kept x mem))
        (fun x mem => (two x mem).trans (others x mem))
        T.base.2 plain
    obtain ⟨more, then_⟩ := L.spent
    refine .done ⟨L.pc, L.stack, L.thread, L.verdict.trans ?_, more, turn_spent then_⟩
    rw [none, evalList, Script.Interpreter.run_nil]
    exact Iff.rfl
  have one : ∀ i, 2 ≤ i → i < 3 → i = 2 := fun i ge lt => by omega
  have T1 : TurnNeeds (Job.redeem j arr x) lib (redeems x) :=
    ⟨⟨T.code, T.loop, T.clear, T.box, T.deep, by change 3 < 2 ^ 61; decide, T.version,
      fun _ _ _ i lt more => absurd (one i (Nat.le_of_lt more) lt) (Nat.ne_of_gt more),
      fun i lt more => absurd (one i (Nat.le_of_lt more) lt) (Nat.ne_of_gt more)⟩, T.base⟩
  have others := (ready.turn_kept turn).2
  have plain1 : readLE t.mem (j.pl.vm + 392) 8 = 0 := by
    have := read_part others (ready.holds.engine.read.field 384 48 (by decide)).1 (off := 8)
      (k := 8) (by decide)
    rw [BitVec.add_assoc] at this
    exact this.trans plain
  have run := scripts_exit (j := Job.redeem j arr x) (S := redeems x) (i := 2) (left := spare)
    (w := w.start (Hits (arr, 96)) (rest.map Item.bytes) 0 spare) (link := link) (s := t)
    (fun i lt ge => by
      obtain rfl := one i ge lt
      exact N arr lined) T1 C (fun i _ none => absurd none some) keep (show 2 < 3 by decide) le_rfl
    (.inr le_rfl) (List.length_pos_iff.mpr some) top (Nat.zero_add _).le round plain1
  refine run.mono fun u E => ?_
  exact Exited.after ⟨E.pc, E.stack, E.thread, E.verdict, E.spent⟩ (turn_spent turn)

end BtcLean.Impl.ISA.RV64.Loop
