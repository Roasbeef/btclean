import BtcLean.Impl.ISA.Scan
import BtcLean.Impl.ISA.Spend.Parse
import BtcLean.Impl.ISA.Spend.ScriptPathRule
import BtcLean.Script.Spend.WitnessProgram

/-!
  # The verdict for a Taproot script path that ends before its script runs

  The rule of Script decides some script-path spends without the interpreter:
  a wrong commitment, an unknown leaf version, a tapscript with an OP_SUCCESS
  opcode, and a tapscript that does not parse.

  Checked claims:
  * Without a commitment the spend fails.
  * With a commitment, an unknown leaf version and an OP_SUCCESS opcode make the
    spend succeed.
  * A tapscript without such an opcode that does not parse makes it fail.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.ISA.Scan (found)
open BtcLean.Script
open BtcLean.Script.Taproot (stripAnnex verifyScriptPath)

variable {flags : Flags} {ctx : SpendContext} {witness inputs : List (List UInt8)}
  {program control script : List UInt8}

/-- The verdict of a script path before its script runs, if there is one. -/
def earlyVerdict (program control script : List UInt8) : Option Bool :=
  if verifyScriptPath program control script = true then
    if control.headD 0 &&& 0xfe = 0xc0 then
      match OpSuccessScan.scan script with
      | .found => some true
      | .malformed => some false
      | .exhausted => none
    else some true
  else some false

/-- A script that does not parse has an OP_SUCCESS opcode before the malformed
token, or the scan ends there. -/
theorem scan_malformed : ∀ {bytes : List UInt8}, found bytes = false → ¬Parses bytes →
    OpSuccessScan.scan bytes = .malformed := by
  intro bytes
  induction bytes using OpSuccessScan.scan.induct with
  | case1 => exact fun _ bad => absurd parses_nil bad
  | case2 op tail hit => simp [found, OpSuccessScan.scan, hit]
  | case3 op tail miss none_ =>
    intro _ _
    rw [OpSuccessScan.scan, ite_eq_right miss]
    split
    · rfl
    · simp_all
  | case4 op tail miss token rest read ih =>
    have step : OpSuccessScan.scan (op :: tail) = OpSuccessScan.scan rest := by
      rw [OpSuccessScan.scan, ite_eq_right miss]
      split <;> simp_all
    intro no bad
    rw [step]
    refine ih (by simpa [found, step] using no) fun yes => bad ?_
    exact (parses_cons op tail).mpr ⟨_, _, read, yes⟩

/-- In a script that parses the scan meets no malformed token. -/
theorem scan_parses : ∀ {bytes : List UInt8}, found bytes = false → Parses bytes →
    OpSuccessScan.scan bytes = .exhausted := by
  intro bytes
  induction bytes using OpSuccessScan.scan.induct with
  | case1 => exact fun _ _ => by rw [OpSuccessScan.scan]
  | case2 op tail hit => simp [found, OpSuccessScan.scan, hit]
  | case3 op tail miss none_ =>
    intro _ yes
    obtain ⟨_, _, read, -⟩ := (parses_cons op tail).mp yes
    simp_all
  | case4 op tail miss token rest read ih =>
    have step : OpSuccessScan.scan (op :: tail) = OpSuccessScan.scan rest := by
      rw [OpSuccessScan.scan, ite_eq_right miss]
      split <;> simp_all
    intro no yes
    rw [step]
    obtain ⟨_, _, same, valid⟩ := (parses_cons op tail).mp yes
    rw [read] at same
    cases same
    exact ih (by simpa [found, step] using no) valid

/-- The early verdict is the verdict of the Taproot rule. -/
theorem earlyVerdict_rule {ok : Bool}
    (split : (stripAnnex witness).reverse = control :: script :: inputs)
    (early : earlyVerdict program control script = some ok) :
    verifyTaproot flags ctx witness program = .ok () ↔ ok = true := by
  unfold earlyVerdict at early
  unfold verifyTaproot
  simp only [split]
  by_cases commit : verifyScriptPath program control script = true
  swap
  · rw [ite_eq_right commit] at early
    cases early
    cases Taproot.ControlBlock.parse control <;> simp [commit]
  rw [ite_eq_left commit] at early
  obtain ⟨cb, parsed, -⟩ := Taproot.commits_parses commit
  have version : cb.leafVersion = control.headD 0 &&& 0xfe := by
    obtain ⟨n, small, size⟩ :=
      (Taproot.ControlBlock.parse_isSome_iff control).mp (by rw [parsed]; rfl)
    rw [ISA.Taproot.parse_block size small] at parsed
    exact congrArg (·.leafVersion) (Option.some.inj parsed).symm
  simp only [parsed, commit, Bool.not_true, Bool.false_eq_true, ite_false, version,
    tapscriptLeafVersion]
  by_cases tap : control.headD 0 &&& 0xfe = 0xc0
  swap
  · rw [ite_eq_right tap] at early ⊢
    cases early
    simp
  rw [ite_eq_left tap] at early ⊢
  unfold executeWitnessScript
  cases scan : OpSuccessScan.scan script <;> rw [scan] at early <;> cases early <;> simp

end BtcLean.Impl.ISA.Spend
