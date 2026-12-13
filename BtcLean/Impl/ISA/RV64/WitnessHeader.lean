import BtcLean.Impl.ISA.RV64.WitnessReturn
import BtcLean.Impl.ISA.RV64.WitnessArithmetic
import BtcLean.Script.Spend.WitnessProgram

/-!
  # Core RV64 witness header decision

  A matching header reaches the version store with the original
  output pointers. All other headers take one of the two false exits.

  Checked claims:
  * The header decision agrees with the version in witnessProgram?.
  * The linked version subtraction produces that version.
-/

namespace BtcLean.Impl.ISA.RV64.Verify.Witness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp guard data stop : Word} {r regs : Nat → Word} {m heap : Memory}
  {p : Permissions} {bytes : List UInt8}

/-- The helper retains the script, version destination and program vector. -/
def Args (r regs : Nat → Word) : Prop :=
  regs 15 = r 10 ∧ regs 11 = r 11 ∧ regs 9 = r 12

/-- For a candidate of legal length, the version and size bytes
determine whether the helper starts building the program. -/
def header (n : Nat) (op size : UInt8) : Option Nat :=
  if (op = 0 ∨ (81 ≤ op.toNat ∧ op.toNat ≤ 96)) ∧ size.toNat + 2 = n then
    some (if op = 0 then 0 else op.toNat - 80)
  else none

/-- The candidate header captures the version selected by the
independent Script witness parser. -/
theorem header_eq (op size : UInt8) (rest : List UInt8)
    (low : 4 ≤ (op :: size :: rest).length) (high : (op :: size :: rest).length ≤ 42) :
    header (op :: size :: rest).length op size =
      (BtcLean.Script.witnessProgram? (op :: size :: rest)).map Prod.fst := by
  simp only [header, BtcLean.Script.witnessProgram?, low, high, true_and]
  split <;> rfl

/-- A match reaches the store of the decoded version. A mismatch
reaches one of the two exits that return false. -/
def Decision (base sp guard : Word) (r : Nat → Word) (m : Memory)
    (v : Option Nat) (t : State) : Prop :=
  match v with
  | none => Miss base sp guard r m t
  | some k => t.pc = base + 194 ∧ t.mem = m ∧ t.regs 13 = word k ∧
      Args r t.regs ∧ Live r t.regs sp guard

/-- A nonzero witness opcode decodes to the version number by
subtracting the opcode immediately before OP_1. -/
theorem versionValue (op : UInt8) (small : 81 ≤ op.toNat ∧ op.toNat ≤ 96) :
    Core.Count.sx (word op.toNat + -80) = word (op.toNat - 80) := by
  have := Tokenizer.word_sub (n := op.toNat) (i := 80) (by omega)
  rw [show word op.toNat + -80 = word op.toNat - word 80 by
    rw [BitVec.sub_eq_add_neg]; rfl, this, Core.Count.sx,
    Tokenizer.extend_small (by omega)]

/-- Loading byte zero gives the zero register value exactly for OP_0. -/
theorem opcodeZero (op : UInt8) : word op.toNat = 0 ↔ op = 0 := by
  have := op.toNat_lt
  rw [← BitVec.toNat_inj, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    ← UInt8.toNat_inj]
  rfl

end BtcLean.Impl.ISA.RV64.Verify.Witness
