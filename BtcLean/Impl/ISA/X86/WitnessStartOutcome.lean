import BtcLean.Impl.ISA.LoopWitnessOpens
import BtcLean.Impl.ISA.X86.WitnessStartGiven
import BtcLean.Impl.ISA.X86.WitnessStartStarted

/-!
  # The answer of verifyWitnessProgram on x86-64

  Checked claim: `delivered` turns the answer for one script into the answer for the
  program.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop (Starts sent)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The function returned an error, and the program starts no script. Or it returned
nil, and the script and its stack are in place. -/
def Outcome (p : Permissions) (H : GoHeap) (I : Word → Prop) (vm main : Word) (v : Setup)
    (program : List UInt8) (items : List Item) (first : Memory) (t : State) : Prop :=
  (t.regs 0 ≠ 0 ∧ ∀ script stack, ¬Starts program (sent items) script stack) ∨
    (t.regs 0 = 0 ∧ ∃ J new limit text room script rest,
      Starts program (sent items) script (rest.map Item.bytes) ∧
      Started p H I J vm main v new limit text room script rest first t.mem)

/-- The return of the function with the outcome. -/
def Returned (p : Permissions) (H : GoHeap) (sp g link : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (vm main : Word) (v : Setup) (program : List UInt8) (items : List Item)
    (cost : Nat) (first : Memory) (t : State) : Prop :=
  Runs link (sp + word 392) g t ∧
    Stage p H layout (v.writes vm main) sp g depth I start first [(384, 8, link)] cost t.mem ∧
    Outcome p H I vm main v program items first t

variable {p : Permissions} {H : GoHeap} {I J : Word → Prop} {vm main text : Word} {v : Setup}
  {program script : List UInt8} {items rest : List Item} {first : Memory} {t : State} {room : Nat}

/-- The script runs exactly if no item of its stack is too long. -/
theorem delivered
    (same : (∀ x ∈ rest, x.bytes.length ≤ 520) →
      Starts program (sent items) script (rest.map Item.bytes))
    (only : ∀ script stack, Starts program (sent items) script stack →
      ∀ x ∈ rest, x.bytes.length ≤ 520)
    (out : (t.regs 0 ≠ 0 ∧ ∃ x ∈ rest, 520 < x.bytes.length) ∨
      (t.regs 0 = 0 ∧ (∀ x ∈ rest, x.bytes.length ≤ 520) ∧ ∃ new limit,
        Started p H I (fun x => J x ∨ Hits (new + word (24 * v.count), 24) x) vm main v new limit
          text room script rest first t.mem)) :
    Outcome p H I vm main v program items first t := by
  rcases out with ⟨bad, x, mem, long⟩ | ⟨nil, all, new, limit, there⟩
  · exact .inl ⟨bad, fun script stack starts =>
      absurd (only script stack starts x mem) (Nat.not_le.mpr long)⟩
  · exact .inr ⟨nil, _, new, limit, text, room, script, rest, same all, there⟩

end BtcLean.Impl.ISA.X86.WitnessStart
