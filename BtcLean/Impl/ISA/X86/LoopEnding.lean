import BtcLean.Impl.ISA.LoopRedeem
import BtcLean.Impl.ISA.X86.LoopOver
import BtcLean.Impl.ISA.X86.LoopResumed

/-!
  # The end of a P2SH input in btcd's loop on x86-64

  After the output script the loop runs the redeem script. For a redeem script without a
  witness program this is the last script. A redeem script with a witness program is followed
  by the check of the witness. This module describes what both cases have in common, so that
  the proofs for the input script and the output script serve both of them.

  Checked claims:
  * The facts on the inputs and on the last fields of the engine survive the scripts.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Script (Token)

/-- How the loop ends after the output script of a P2SH input. The engine and the inputs have
the facts `F`, and the input script leaves a `Good` stack. The loop has `spare` bytes of heap
and returns the verdict of `Rule` on the redeem script and the items below it. It may also change
the ranges `ex`. The first argument of `F` is the goroutine. -/
structure Ending (j : Job) (lib : Library) (S : Scripts) (ex : List (Word × Nat)) (spare : Nat)
    (F : Word → (Word → Prop) → Memory → Prop) (Good : List (List UInt8) → Prop)
    (Rule : List UInt8 → List (List UInt8) → Prop) : Prop where
  /-- The facts depend on the inputs and on the last fields of the engine. -/
  steady : j.pl.vm.toNat + 440 ≤ 2 ^ 64 → ∀ g I J m heap, F g I m →
    (∀ x, I x → J x ∧ heap x = m x) → (∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x) →
      F g J heap
  /-- The engine has no witness program, or the output script and the redeem script
  ignore it. -/
  quiet : ∀ g I m, F g I m → readLE m (j.pl.vm + 392) 8 = 0 ∨
    (∀ t ∈ Token.readAll (S 1).1, Bare t.opcode) ∧
      ∀ stack, Good stack → ∀ x ∈ stack, ∀ t ∈ Token.readAll x, Bare t.opcode
  /-- The rule needs a script that parses. -/
  parses : ∀ x rest, Rule x rest → Spend.Parses x
  /-- The end of the loop. -/
  exits : ∀ {w : Turn} {link new : Word} {x : Item} {rest : List Item} {m : Memory} {t : State},
    Good (x.bytes :: rest.map Item.bytes) → x.bytes.length ≤ 520 → Spend.Parses x.bytes →
      64 ≤ w.a.top → link.toNat < 2 ^ 47 → F w.g w.I m →
        Resumed (j.script S 1) w link new x rest spare m t →
          Served j.p lib
            (Over (j.script S 1) w link ex (Rule x.bytes (rest.map Item.bytes)) m) t

variable {j : Job} {lib : Library} {S : Scripts} {spare i cost : Nat}
  {ex : List (Word × Nat)} {F : Word → (Word → Prop) → Memory → Prop}
  {Good : List (List UInt8) → Prop}
  {Rule : List UInt8 → List (List UInt8) → Prop} {w w' : Turn} {m heap : Memory}
  {J : Word → Prop}

/-- The facts survive the run of a script. -/
theorem Ending.went (E : Ending j lib S ex spare F Good Rule) (facts : F w.g w.I m)
    (h : Ready ((j.script S i).under 256) w m)
    (went : Went ((j.script S i).under 256) w w' cost m heap) : F w'.g w'.I heap :=
  went.same.2.1.symm ▸ E.steady h.holds.engine.read.1 _ _ _ _ _ facts
    (fun x mem => ⟨(went.inputs x).mpr (.inl mem),
    (h.stretch (loop_stretch went.spent)).1 x mem⟩)
    (went.rest h.toPrimed (j.pl.vm + 384, 48) (.tail _ (.tail _ (.head _))))

/-- They survive the change between two scripts, which may add inputs. -/
theorem Ending.turned (E : Ending j lib S ex spare F Good Rule) (facts : F w.g w.I m)
    (h : Ready ((j.script S i).under 256) w m)
    (spent : GoSpent j.H w.a.sp (turnWords j.pl) cost m heap) :
    F w.g (fun x => w.I x ∨ J x) heap :=
  E.steady h.holds.engine.read.1 _ _ _ _ _ facts (fun x mem => ⟨.inl mem,
    (h.stretch (turn_spent spent)).1 x mem⟩) (h.turn_kept spent).2

end BtcLean.Impl.ISA.X86.Loop
