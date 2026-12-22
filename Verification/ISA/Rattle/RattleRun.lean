import RattleStep
import RattleCycleEntry
import RattleMemoryFS

/-!
  # Finite sequences of Rattle processor cycles

  Consecutive cycles share registers and physical memory. The number
  of cycles and the small-machine endpoint are independent of local
  choices, the initial flags and the physical address bias.

  Checked claims:
  * An empty sequence keeps the original state.
  * A checked cycle can precede an already verified sequence.
  * The initial correspondence has concrete witnesses.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open _root_.X86.Decode (Dialect)

/-- Run exactly this many complete fetch and execute cycles. -/
def cycles (cpu : CpuModel) : Nat → Regs → Prog Regs
  | 0, r => .ret r
  | k + 1, r => (instructionCycle.run cpu r).bind (cycles cpu k)

/-- The physical array implements the byte memory and the same initial
control fields remain in force at the current instruction. -/
def Realizes (tls : Bool) (bias : Nat) (initial : Regs) (s : State)
    (ram : Contents) (r : Regs) : Prop :=
  Backs bias ram s.mem ∧ Controls initial r ∧ Ordinary r ∧ r.rip = s.pc ∧
    SameGprs s r ∧ SameFlags s.flags r.flags ∧ ThreadBase tls s r

/-- The same number of cycles works for any admissible machine state and
either decoder. Every completion realizes the same small-machine result. -/
def Runs (tls : Bool) (s t : State) (k : Nat) : Prop :=
  ∀ {d : Dialect} {bias : Nat} {initial r : Regs} {ram : Contents},
    Tested d → bias % pageBytes = 0 → Realizes tls bias initial s ram r →
    RamRun bias (Realizes tls bias initial t) ram (cycles d.cpu k r)

variable {tls : Bool} {s t u : State} {k : Nat} {rules : Instruction → Instr → Bool}
  {code : Array Byte} {base : Word} {ops : Intervals} {p : RV64.Permissions}

/-- A zero-length sequence terminates in the same physical state. -/
theorem runs_zero (tls : Bool) (s : State) : Runs tls s s 0 := by
  intro _ _ _ _ _ _ _ h
  exact .ret h

/-- The final memory of the cycle becomes the initial memory for
the remaining cycles, for every processor choice at this step. -/
theorem Runs.prepend (tail : Runs tls t u k)
    (full : allCovered rules code = true) (sound : SoundRules tls rules)
    (scan : sweep code 0 code.size = some ops) (mapped : Mapped base code s.mem)
    (atPC : Boundary base ops s) (step : CheckedStep p s t)
    (noCall : ∀ disp n, firstDecode (parcels s.mem s.pc) 15 ≠ some (.call disp, n))
    (aligned : ∀ op n, firstDecode (parcels s.mem s.pc) 15 = some (op, n) → Aligned op n s) :
    Runs tls s u (k + 1) := by
  intro d bias initial r ram cpu page matchStart
  obtain ⟨back, preserve, quiet, pc, regs, flags, fs⟩ := matchStart
  have dispatch := checked_cycle full sound scan mapped atPC step noCall aligned
    cpu quiet pc regs flags fs page back
  refine dispatch.bind (cycles d.cpu k) ?_
  intro out q reply
  obtain ⟨data, ctl, next, same, _, obs⟩ := reply
  refine tail cpu page ⟨data, preserve.trans ctl, ctl.ordinary quiet, next, same, obs, ?_⟩
  intro need
  obtain ⟨_, _, _, _, _, _, done, _⟩ := step
  rw [execute_fsBase done]
  rw [ctl.fs]
  exact fs need

/-- For arbitrary arithmetic flags the entry register image and physical
array realize the supplied state with every required user address. -/
theorem realizes_entry (s : State) (bias : Nat) (flags : _root_.X86.Flags)
    (unknown : s.flags = .unknown) (user : s.pc.toNat < 2 ^ 47)
    (thread : tls = true → s.fsBase.toNat < 2 ^ 47) :
    Realizes tls bias (entryRegs s flags) s (ramImage bias s.mem) (entryRegs s flags) := by
  obtain ⟨mode, _, _, pc, regs, obs, _⟩ := ordinary_entry flags unknown user
  exact ⟨ramImage_backs _ _, rfl, mode, pc, regs, obs,
    fun need => ⟨entry_fs flags (thread need), thread need⟩⟩

#assert_axioms runs_zero
#assert_axioms Runs.prepend
#assert_axioms realizes_entry

end BtcLean.Impl.ISA.X86.Rattle
