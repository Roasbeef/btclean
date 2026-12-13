import BtcLean.Impl.ISA.RV64.WitnessInline
import BtcLean.Impl.ISA.RV64.WitnessExternal
import BtcLean.Impl.ISA.RV64.WitnessSize

/-!
  # RV64 header reads from a represented script

  The size comparison ensures the first two accesses stay within
  the script. No program bytes need to be read to decide the version.

  Checked claims:
  * The header reads lead to the original script's witness decision.
  * All lengths outside the witness range fail in the Script parser.
-/

namespace BtcLean.Impl.ISA.RV64.Verify.Witness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp guard data stop : Word} {r regs : Nat → Word} {m heap : Memory}
  {p : Permissions} {bytes : List UInt8}

/-- At a candidate entry, the version and size reads select the
same witness version as the independent Script parser. -/
theorem inspect {t : State} (mapped : Text.Mapped base coreRV64IsWitnessProgram m)
    (ex : TextAccess p base coreRV64IsWitnessProgram.size)
    (view : ScriptRange m data stop bytes) (span : Span p.readable data bytes.length)
    (bounds : 4 ≤ bytes.length ∧ bytes.length ≤ 42)
    (found : Candidate base sp guard data r m bytes.length p t) :
    CheckedArrives p t
      (Decision base sp guard r m ((BtcLean.Script.witnessProgram? bytes).map Prod.fst)) := by
  obtain ⟨pc, regs, mem⟩ := t
  obtain ⟨same, live, args, cases⟩ := found
  dsimp only at same live args cases
  subst mem
  have first : DataAccess p.readable data 1 :=
    ⟨Nat.mod_one _, by simpa using span.field 0 1 (by omega)⟩
  have next : DataAccess p.readable (data + 1) 1 :=
    ⟨Nat.mod_one _, span.field 1 1 (by omega)⟩
  match bytes with
  | [] | [_] => simp at bounds
  | op :: size :: rest =>
    rw [← header_eq op size rest bounds.1 bounds.2]
    have tail : ScriptRange m (data + 1) stop (size :: rest) :=
      view.drop (k := 1) (by simp)
    rcases cases with ⟨rfl, arg, ptr, len⟩ | ⟨rfl, arg, access, len⟩
    · exact inlineHeader mapped ex live args arg ptr len bounds.2 first next view.opcode tail.opcode
    · exact externalHeader mapped ex live args arg access len bounds.2 first next
        view.opcode tail.opcode

/-- The independent Script parser returns none for lengths outside
the candidate range. -/
theorem outside (bad : ¬(4 ≤ bytes.length ∧ bytes.length ≤ 42)) :
    BtcLean.Script.witnessProgram? bytes = none := by
  match bytes with
  | [] | [_] => rfl
  | _ :: _ :: _ =>
    rw [BtcLean.Script.witnessProgram?]
    split
    · next h => exact False.elim (bad ⟨h.1, h.2.1⟩)
    · rfl

end BtcLean.Impl.ISA.RV64.Verify.Witness
