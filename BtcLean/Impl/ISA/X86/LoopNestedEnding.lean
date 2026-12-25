import BtcLean.Impl.ISA.LoopNestedProgram
import BtcLean.Impl.ISA.X86.LoopEnding
import BtcLean.Impl.ISA.X86.LoopProgramExit
import BtcLean.Impl.ISA.X86.LoopRedeems

/-!
  # The end of a P2SH input with a witness program on x86-64

  The redeem script leaves a version-zero witness program. Then the loop checks the
  witness and runs the witness script, which is the fourth script of the engine.

  Checked claims:
  * The loop returns the verdict of the rule on the program and the witness.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (witnessProgram?)

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {S : Scripts} {w : Turn} {m heap : Memory} {t : State}
  {link prog wit new text : Word} {program redeem script : List UInt8} {items : List Item}
  {good : Prop} {i room d e k fee c cap f h pays turn pay copy cost spare : Nat}

/-- The new list of scripts was free at the end of the output script, so its last row
is no change since then. -/
theorem Over.redeemed {stack : List (List UInt8)}
    (h : Over (j.relist new 3 2 text cap script) (w.start (Hits (new, 72)) stack 0 spare) link
      (spareRows (j.relist new 3 2 text cap script).pl 4) good heap t)
    (free : ∀ i < 96, ¬j.H.live m (new + word i))
    (turn : GoSpent j.H w.a.sp (turnWords j.pl) cost m heap) : Over j w link [] good m t := by
  obtain ⟨more, spent⟩ := h.spent
  refine ⟨h.run, h.verdict, cost + more, turn.grown.trans spent.grown, fun y safe away => ?_⟩
  refine (spent.kept y (safe.grown turn.grown) fun r mem => ?_).trans
    (turn.kept y safe fun r mem => away r (.tail _ (turn_stretch mem)))
  rcases List.mem_append.mp mem with row | mem
  · rw [redeem_row] at row
    obtain rfl := List.mem_singleton.mp row
    by_contra! inside
    obtain ⟨i, lt, rfl⟩ := Hits.offset (r := (new + word 72, 24)) inside
    refine free (72 + i) (by dsimp only at lt; omega) ?_
    rw [word, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact safe.live
  · exact away r mem

/-- The redeem script leaves the program, and the witness decides. -/
theorem program_ends (N : RedeemNeeds j lib d e k fee c S)
    (Q : ∀ table text cap script,
      ProgramNeeds (j.relist table 3 2 text cap script) lib d k f h pays turn pay copy)
    (found : witnessProgram? redeem = some (0, program)) :
    Ending j lib S (programBudget j pay copy) (Asks j i prog program wit items room)
      (fun stack => stack = [redeem])
      (RunsProgram j.ctx program (items.map Item.bytes).reverse) where
  steady fits _ _ _ _ facts same last := facts.steady fits same last
  quiet _ _ _ := .inr ⟨scriptHash_bare N.lock, fun stack eq x mem => by
    rw [eq] at mem
    exact List.mem_singleton.mp mem ▸ program_bare found⟩
  parses _ _ := runsProgram_parses
  exits {w link new x rest m t} same small valid top canonical facts more := by
    replace same : x.bytes = redeem := (List.cons.inj same).1
    have filled : x.bytes ≠ [] := by
      rw [same, (program_shape found).1]
      exact List.cons_ne_nil _ _
    have ready := more.ready
    obtain ⟨cost, spent⟩ := more.spent
    rcases more.place with ⟨none, _⟩ | ⟨_, round, spares⟩
    · exact absurd none filled
    have kept : Asks j i prog program wit items room (fun y => w.I y ∨ Hits (new, 72) y) t.mem :=
      facts.steady ready.holds.engine.read.1 (fun y mem =>
        ⟨.inl mem, (ready.stretch (turn_spent spent)).1 y mem⟩) (ready.turn_kept spent).2
    have T := N.turn.toEndNeeds
    exact (program_runs (j := j.relist new 3 2 x.ptr x.cap x.bytes)
      (w := w.start (Hits (new, 72)) (rest.map Item.bytes) 0 (programBudget j pay copy))
      (N.redeem new x.ptr x.cap x.bytes more.lined small valid)
      ⟨⟨T.code, T.loop, T.clear, T.error, T.deep⟩, T.version, T.base⟩ (Q _ _ _ _)
      ⟨kept.1, kept.2, spares⟩ round (List.length_pos_iff.mpr filled) top canonical le_rfl).mono
      fun u L => Over.redeemed (j := j.script S 1) L more.free spent

end BtcLean.Impl.ISA.X86.Loop
