import BtcLean.Impl.ISA.LoopNestedRule
import BtcLean.Impl.ISA.RV64.LoopEnding
import BtcLean.Impl.ISA.RV64.LoopNative
import BtcLean.Impl.ISA.RV64.LoopResumed

/-!
  # The end of a P2SH input with a witness program on RV64

  The redeem script leaves a version-zero witness program. Then the loop checks the
  witness and runs the witness script, which is the fourth script of the engine.

  Checked claims:
  * The loop returns the verdict of the rule on the program and the witness.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (witnessProgram? isPayToScriptHash)
open BtcLean.Script.Interpreter (run)

set_option maxRecDepth 100000

/-- The engine holds a version-zero program and the witness of the input `i`. -/
def Asks (j : Job) (i : Nat) (prog : Word) (program : List UInt8) (wit : Word)
    (items : List Item) (room : Nat) (I : Word → Prop) (m : Memory) : Prop :=
  WitnessInput j.p j.pl.vm i prog program wit items room I m ∧
    Programs j.pl.vm prog program.length m

/-- The rule for a redeem script that leaves the program. -/
def RunsProgram (ctx : Script.Context) (program : List UInt8) (witness : List (List UInt8))
    (redeem : List UInt8) (rest : List (List UInt8)) : Prop :=
  ProgramLeft ctx program witness
    ((run { ctx with script := redeem } redeem (.initial rest 0)).map (·.stack))

variable {j : Job} {lib : Library} {S : Scripts} {w : Turn} {m heap : Memory} {t : State}
  {link prog wit arr : Word} {program redeem : List UInt8} {items : List Item} {x : Item}
  {good : Prop} {i room e depth fee turn copy cost spare : Nat}

/-- These facts need only the inputs and the last fields of the engine. -/
theorem Asks.steady {I J : Word → Prop} (h : Asks j i prog program wit items room I m)
    (fits : j.pl.vm.toNat + 440 ≤ 2 ^ 64) (same : ∀ x, I x → J x ∧ heap x = m x)
    (last : ∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x) :
    Asks j i prog program wit items room J heap := by
  have base : (j.pl.vm + 384).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (384 : Word).toNat = 384 by decide]
    omega
  have at_ (off : Nat) (inner : off + 8 ≤ 48) :
      readLE heap (j.pl.vm + (384 + word off)) 8 = readLE m (j.pl.vm + (384 + word off)) 8 := by
    rw [← BitVec.add_assoc]
    exact read_part last base inner
  exact ⟨h.1.steady same, (at_ 8 (by decide)).trans h.2.1, (at_ 16 (by decide)).trans h.2.2.1,
    (at_ 0 (by decide)).trans h.2.2.2⟩

/-- The new list of scripts was free at the end of the output script, so its last row
is no change since then. -/
theorem Over.redeemed {stack : List (List UInt8)}
    (h : Over (Job.redeem j arr x) (w.start (Hits (arr, 72)) stack 0 spare) link
      (spareRows (Job.redeem j arr x).pl 4 ++ stretchWords j w) good heap t)
    (free : ∀ i < 96, ¬j.H.live m (arr + word i))
    (turn : GoSpent j.H w.a.sp (turnWords j.pl) cost m heap) : Exited j w link good m t := by
  obtain ⟨more, spent⟩ := h.spent
  refine ⟨h.pc, h.stack, h.thread, h.verdict, cost + more, turn.grown.trans spent.grown,
    fun y safe away => ?_⟩
  refine (spent.kept y (safe.grown turn.grown) fun r mem => ?_).trans
    (turn.kept y safe fun r mem => away r (turn_stretch mem))
  rcases List.mem_append.mp mem with row | mem
  · rw [redeem_row] at row
    obtain rfl := List.mem_singleton.mp row
    by_contra! inside
    obtain ⟨i, lt, rfl⟩ := Hits.offset (r := (arr + word 72, 24)) inside
    refine free (72 + i) (by dsimp only at lt; omega) ?_
    rw [word, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact safe.live
  · exact away r mem

/-- The redeem script leaves the program, and the witness decides. -/
theorem program_ends (T : TurnNeeds j lib S) (P : HashNeeds j lib S) (first : j.pl.index = 0)
    (R : ∀ arr x, arr.toNat % 8 = 0 → x.bytes.length ≤ 520 →
      StepNeeds (Job.redeem (Job.at_ j S 1) arr x) lib)
    (Q : VerifyNeeds j lib e depth fee turn copy)
    (steps : ∀ list x arr text size script, arr.toNat % 8 = 0 → script.length ≤ 10000 →
      StepNeeds ((Job.redeem (Job.at_ j S 1) list x).witness arr text size script) lib)
    (lock : isPayToScriptHash (S 1).1 = true)
    (found : witnessProgram? redeem = some (0, program)) :
    Ending j lib S (programBudget j turn copy) (Asks j i prog program wit items room)
      (fun stack => stack = [redeem])
      (RunsProgram j.ctx program (items.map Item.bytes).reverse) where
  steady fits _ _ _ _ facts same last := facts.steady fits same last
  quiet _ _ _ := .inr ⟨scriptHash_bare lock, fun stack eq x mem => by
    rw [eq] at mem
    exact List.mem_singleton.mp mem ▸ program_bare found⟩
  parses x rest h := by
    unfold RunsProgram at h
    cases result : run { j.ctx with script := x } x (.initial rest 0) with
    | error e =>
      rw [result] at h
      exact h.elim
    | ok st => exact Spend.parses_of_run result
  exits {w link x rest m t} same small top facts more := by
    replace same : x.bytes = redeem := (List.cons.inj same).1
    have filled : x.bytes ≠ [] := by
      rw [same, (program_shape found).1]
      exact List.cons_ne_nil _ _
    obtain ⟨ready, ⟨none, _⟩ | ⟨arr, lined, free, _, round, spares, cost, turn_⟩⟩ := more
    · exact absurd none filled
    have T1 := (T.at_ (i := 1) (by omega)).redeem arr x
    have kept : Asks j i prog program wit items room (fun y => w.I y ∨ Hits (arr, 72) y) t.mem :=
      facts.steady ready.holds.engine.read.1 (fun y mem =>
        ⟨.inl mem, (ready.stretch (turn_spent turn_)).1 y mem⟩) (ready.turn_kept turn_).2
    have run := program_runs (j := Job.redeem (Job.at_ j S 1) arr x)
      (w := w.start (Hits (arr, 72)) (rest.map Item.bytes) 0 (programBudget j turn copy))
      (R arr x lined small) T1.toEndNeeds P.check ⟨Q.code, Q.deep, Q.cached, Q.turns, Q.copies⟩
      (steps arr x) ⟨kept.1, kept.2, spares⟩ round (List.length_pos_iff.mpr filled) top rfl T.base.2
      (.inr ⟨rfl, fun I m extra => by
        have := P.marked I m extra
        exact fun zero => absurd (this.symm.trans zero) (by decide)⟩) le_rfl
    exact run.mono fun u L => Over.redeemed (j := Job.at_ j S 1) L free turn_

end BtcLean.Impl.ISA.RV64.Loop
