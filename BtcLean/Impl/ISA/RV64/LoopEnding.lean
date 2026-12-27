import BtcLean.Impl.ISA.RV64.LoopExit
import BtcLean.Impl.ISA.RV64.LoopOutput
import BtcLean.Impl.ISA.RV64.LoopWidens

/-!
  # The end of a P2SH input on RV64

  The loop runs the input script and the output script of a P2SH input. Then it goes
  on with the redeem script. That script may leave a witness program. This module
  states what the first two scripts need to know about the rest.

  Checked claims:
  * The facts on the engine survive the run of a script.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Script (Token)

/-- How the loop ends after the output script of a P2SH input. The engine and the
inputs have the facts `F`, and the input script leaves a `Good` stack. The loop has `spare`
bytes of heap and returns the verdict of `Rule` on the redeem script and the items
below it. It may write the ranges `ex` besides its own words. -/
structure Ending (j : Job) (lib : Library) (S : Scripts) (spare : Nat) (ex : List (Word × Nat))
    (F : (Word → Prop) → Memory → Prop) (Good : List (List UInt8) → Prop)
    (Rule : List UInt8 → List (List UInt8) → Prop) : Prop where
  /-- The facts depend on the inputs and on the last fields of the engine. -/
  steady : j.pl.vm.toNat + 440 ≤ 2 ^ 64 → ∀ I J m heap, F I m → (∀ x, I x → J x ∧ heap x = m x) →
    (∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x) → F J heap
  /-- The engine has no witness program, or the output script and the redeem script
  ignore it. -/
  quiet : ∀ I m, F I m → readLE m (j.pl.vm + 392) 8 = 0 ∨
    (∀ t ∈ Token.readAll (S 1).1, Bare t.opcode) ∧
      ∀ stack, Good stack → ∀ x ∈ stack, ∀ t ∈ Token.readAll x, Bare t.opcode
  /-- The rule needs a script that parses. -/
  parses : ∀ x rest, Rule x rest → Spend.Parses x
  /-- The end of the loop. -/
  exits : ∀ {w : Turn} {link : Word} {x : Item} {rest : List Item} {m : Memory} {t : State},
    Good (x.bytes :: rest.map Item.bytes) → x.bytes.length ≤ 520 → 48 ≤ w.a.top → F w.I m →
      Widens j w ex →
      Resumed (Job.at_ j S 1) w link x rest spare m t →
        Served j.p lib
          (Over (Job.at_ j S 1) w link (ex ++ stretchWords (Job.at_ j S 1) w)
            (Rule x.bytes (rest.map Item.bytes)) m) t

variable {j : Job} {lib : Library} {S : Scripts} {spare i cost : Nat} {ex : List (Word × Nat)}
  {F : (Word → Prop) → Memory → Prop} {Good : List (List UInt8) → Prop}
  {Rule : List UInt8 → List (List UInt8) → Prop} {w w' : Turn} {m heap : Memory}

/-- The facts survive the run of a script. -/
theorem Ending.went (E : Ending j lib S spare ex F Good Rule) (facts : F w.I m)
    (h : Ready ((Job.at_ j S i).under 256) w m)
    (went : Went ((Job.at_ j S i).under 256) w w' cost m heap) : F w'.I heap :=
  E.steady h.holds.engine.read.1 _ _ _ _ facts (fun x mem => ⟨(went.inputs x).mpr (.inl mem),
    (h.stretch (loop_stretch went.spent)).1 x mem⟩)
    (went.rest h.toPrimed (j.pl.vm + 384, 48) (.tail _ (.tail _ (.head _))))

end BtcLean.Impl.ISA.RV64.Loop
