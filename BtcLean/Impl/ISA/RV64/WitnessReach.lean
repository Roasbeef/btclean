import BtcLean.Impl.ISA.RV64.WitnessInputs
import BtcLean.Impl.ISA.RV64.WitnessMatch
import BtcLean.Impl.ISA.RV64.WitnessSelect
import BtcLean.Impl.ISA.RV64.WitnessRequest
import BtcLean.Impl.ISA.RV64.WitnessWrites

/-!
  # From the RV64 witness parser to operator new

  The version decision determines whether the helper allocates. A
  match writes the decoded value, reloads the original prevector and
  clears the three temporary fields before requesting the program size.

  Checked claims:
  * A match reaches the allocation with its exact size and source.
  * Only the helper frame and version field have changed.
-/

namespace BtcLean.Impl.ISA.RV64.Verify.Witness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp guard data stop : Word} {r regs : Nat → Word} {m heap : Memory}
  {p : Permissions} {bytes : List UInt8}

variable {live : Word → Prop} {k : Nat} {program : List UInt8}

/-- The linked helper reaches operator new for a matching program
with the original source, the length of the parsed program and the
version written to the caller's word. -/
theorem reachNew (env : Inputs p live m base sp guard data stop r bytes)
    (ok : BtcLean.Script.witnessProgram? bytes = some (k, program)) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      t.pc = base + 0x204cca ∧ t.regs 1 = base + 248 ∧ t.regs 10 = word program.length ∧
      Pending r t.regs sp guard (data + 2) program.length ∧ Writes r m t.mem sp guard k) := by
  obtain ⟨mapped, safe⟩ := env.code
  obtain ⟨layout, size, access, obj, gap⟩ := env.layout
  obtain ⟨view, span, _, script, _⟩ := env.script
  obtain ⟨write, stack, _⟩ := env.caller
  obtain ⟨cell, away, pointer⟩ := env.cell
  obtain ⟨writeK, _, separate, _⟩ := env.version
  have ex := env.dest.text.1
  have aligned : sp.toNat % 8 = 0 := by have := env.dest.frame.2.2.1; omega
  obtain ⟨⟨pc, rs, heap⟩, path, saved, decision⟩ := decideHeader mapped safe write aligned stack
    cell away pointer env.dest.key.1 env.key.1 size access layout view obj script span ex
  rw [ok, Option.map_some] at decision
  obtain ⟨addr, _, value, args, held⟩ := decision
  dsimp only at addr value args held saved
  subst pc
  have code := saved.1.mapped safe mapped
  obtain ⟨len, _, pos, high, _⟩ := range ok
  rw [len] at layout
  obtain ⟨⟨dest, next, mem⟩, check, join, same, start, last, vec, kept⟩ :=
    select code ex separate writeK gap args held value size access (layout.after saved.1 obj) high
  dsimp only at join same start last vec kept
  subst dest mem
  have now := code.afterStore (a := r 11) 4 (word k) separate
  have temp : Span p.writable sp 24 := by simpa using write.field 0 24 (by decide)
  obtain ⟨t, call, target, link, arg, pending, frame⟩ :=
    request now ex (Output.narrow safe (by decide)) temp aligned kept vec start last (by omega) high
  exact ⟨t, path.trans (check.trans call), target, link, arg, pending, heap, saved, frame⟩

end BtcLean.Impl.ISA.RV64.Verify.Witness
