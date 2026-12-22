import RattleBoundaries
import RattleCoverage
import RattleMemoryPrefix

/-!
  # From a checked decoder row to a complete processor cycle

  Use the width established by the local decoder. Find that same
  instruction in the mapped bytes with Rattle, then follow its fetch,
  execution, data effects and final single-step check.

  Checked claims:
  * A checked row supplies the Rattle instruction and dispatch proof.
  * A checked step at an instruction boundary runs a complete cycle
    on every permitted reply to the model's processor choices.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open _root_.X86.Decode (Dialect)

variable {code : Array Byte} {count off n : Nat} {base : Word}
  {p : RV64.Permissions} {d : Dialect} {r : Regs} {s t : State}
  {ops : Intervals} {op : Instruction} {rules : Instruction → Instr → Bool}
  {needFS : Bool} {ram : Contents} {bias : Nat}

/-- The thread base must agree when an instruction can use FS. -/
def ThreadBase (need : Bool) (s : State) (r : Regs) : Prop :=
  need = true → r.fs.base = s.fsBase ∧ s.fsBase.toNat < 2 ^ 47

/-- A rule discharges dispatch on a checked row, including every local choice.
Direct calls must be excluded separately by the path proof. -/
def SoundRules (need : Bool) (rules : Instruction → Instr → Bool) : Prop :=
  ∀ {p : RV64.Permissions} {s t : State} {r : Regs} {cpu : CpuModel}
    {op : Instruction} {n : Nat} {i : Instr}, rules op i = true →
    (∀ disp, op ≠ .call disp) → SameGprs s r → SameFlags s.flags r.flags →
    r.rip = s.pc → Ordinary r → ThreadBase need s r → Allowed p s n op →
    Aligned op n s → execute op n s = some t → t.pc.toNat < 2 ^ 47 → Handles p s t r cpu i n

/-- The btcd rules never read FS and apply to every covered instruction. -/
theorem btcd_rules : SoundRules false covered := by
  intro _ _ _ _ _ _ _ _ good _ regs flags pc quiet _ allow align run limit
  exact covered_sound good regs flags pc quiet allow align run limit

/-- A checked image supplies an instruction with a valid dispatch rule
at the exact byte offset and length selected by the small machine. -/
theorem covered_decode (full : allCovered rules code = true)
    (scan : sweep code 0 code.size = some ops) (mem : (off, off + n, op) ∈ ops)
    (mapped : Mapped base code s.mem) (cpu : Tested d)
    (pc : s.pc = base + BitVec.ofNat 64 off) :
    firstDecode (parcels s.mem s.pc) 15 = some (op, n) ∧
    ∃ i, decodeBytes d (parcels s.mem s.pc n) = some i ∧ rules op i = true := by
  have dec := sweep_decodes scan mem
  rw [pc]
  refine ⟨fetch_of_decodeAt mapped dec, ?_⟩
  obtain ⟨xs, exactScan, passed⟩ := (Option.any_eq_true _ _).mp full
  cases Option.some.inj (exactScan.symm.trans scan)
  have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp passed _ mem)
  have test : covers rules code d off (off + n) op = true := by
    rcases cpu with rfl | rfl
    · exact both.1
    exact both.2
  unfold covers at test
  rw [Array.toList_extract, List.extract_eq_take_drop, Nat.add_sub_cancel_left] at test
  rw [parcels_eq_slice mapped (decodeAt_first dec).2.2.1]
  exact (Option.any_eq_true _ _).mp test

/-- The same RAM carries instruction fetch, data access and any writes.
Execution preserves the control fields and agrees on the next PC,
sixteen registers and every flag test the small machine defines. -/
theorem checked_cycle (full : allCovered rules code = true) (sound : SoundRules needFS rules)
    (scan : sweep code 0 code.size = some ops) (mapped : Mapped base code s.mem)
    (atPC : Boundary base ops s) (step : CheckedStep p s t)
    (notCall : ∀ disp n, firstDecode (parcels s.mem s.pc) 15 ≠ some (.call disp, n))
    (aligned : ∀ op n, firstDecode (parcels s.mem s.pc) 15 = some (op, n) → Aligned op n s)
    (cpu : Tested d) (quiet : Ordinary r) (pc : r.rip = s.pc) (regs : SameGprs s r)
    (flags : SameFlags s.flags r.flags) (fs : ThreadBase needFS s r)
    (page : bias % pageBytes = 0) (memory : Backs bias ram s.mem) :
    RamRun bias (fun out q => Backs bias out t.mem ∧ Controls r q ∧
      q.rip = t.pc ∧ SameGprs t q ∧ Flat q ∧ SameFlags t.flags q.flags) ram
      (instructionCycle.run d.cpu r) := by
  obtain ⟨off, width, inst, mem, addr⟩ := atPC
  obtain ⟨first, i, dec, check⟩ := covered_decode full scan mem mapped cpu addr
  obtain ⟨op, n, read, _, span, access, exec, target⟩ := step
  cases Option.some.inj (first.symm.trans read)
  have no : ∀ disp, inst ≠ .call disp := by
    intro disp eq
    subst inst
    exact notCall _ _ first
  have eff : Handles p s t r d.cpu i width :=
    sound check no regs flags pc quiet fs access (aligned _ _ first) exec target
  rw [← pc] at span dec
  exact cycle_ram quiet cpu span dec eff page memory

#assert_axioms btcd_rules
#assert_axioms covered_decode
#assert_axioms checked_cycle

end BtcLean.Impl.ISA.X86.Rattle
