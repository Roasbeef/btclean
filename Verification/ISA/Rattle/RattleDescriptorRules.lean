import RattleFrameRules
import RattleRelativeCall

/-!
  # Building the local error descriptor and calling the conversion service

  Three stack stores receive the error code and string header.
  Each RIP-relative LEA uses the address after the current instruction.
  The direct CALL rule handles both target-check order choices.

  Checked claims:
  * Each matched store emits its complete immediate at the linked address.
  * LEA and CALL agree on the fallthrough used for addresses and links.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000


variable {p : RV64.Permissions} {s t : State} {r : Regs} {cpu : CpuModel} {n : Nat}

private theorem store_immediate {seg : Seg} {b : Gpr} {ix : Option Index} {d : Word}
    (v : Word) (low : LowAddress b ix) (ds : seg = .ds ∨ seg = .ss)
    (same : SameGprs s r) (flags : SameFlags s.flags r.flags)
    (pc : r.rip = s.pc) (flat : Flat r)
    (allow : Allowed p s n (.mov true (memOperand b ix d) (.imm v)))
    (aligned : Aligned (.mov true (memOperand b ix d) (.imm v)) n s)
    (exec : execute (.mov true (memOperand b ix d) (.imm v)) n s = some t) :
    Corresponds p s t r cpu
      (.move (.mov .b64 (.mem (memAddress seg b ix d) (.imm v)))) n := by
  cases Option.some.inj exec
  let u := { r with rip := r.rip + BitVec.ofNat 64 n }
  have span : UserSpan p.writable (memOffset s b ix d) 8 := allow.2
  have events := (translated_operand (r := u) (s := s) ⟨cpu, r⟩ .write same low flat ds
    (.inr rfl) span aligned.1).store ⟨cpu, r⟩ v (.inr rfl)
  exact ⟨_, .write span (.inr rfl) aligned.1 events .ret,
    congrArg (· + BitVec.ofNat 64 n) pc, same, flat, rfl, flags⟩

/-- A matched local descriptor store, a RIP-relative address or
a direct near CALL with exactly the signed decoded displacement. -/
def descriptorOK (op : Instruction) : Instr → Bool
  | .move (.mov .b64 (.mem ⟨seg, .regs (some b) ix, d, .b64⟩ (.imm v))) =>
    sharedAddress seg b ix && decide (op = .mov true (memOperand b ix d) (.imm v))
  | .move (.lea .b64 dst ⟨_, .rip, d, .b64⟩) =>
    decide (dst.number < 16 ∧ op = .lea true dst.number (.rip d))
  | .branch (.call .b64 disp) => decide (op = .call disp.toInt)
  | _ => false

/-- All matched descriptor operations have permitted effects and
the same registers, target, flags and resulting user memory under
every resolution of Rattle's call-order choice. -/
theorem descriptorOK_sound {op : Instruction} {i : Instr}
    (valid : descriptorOK op i = true) (same : SameGprs s r) (flags : SameFlags s.flags r.flags)
    (pc : r.rip = s.pc) (quiet : Ordinary r) (allow : Allowed p s n op)
    (aligned : SpendAligned op n s) (exec : execute op n s = some t)
    (target : t.pc.toNat < 2 ^ 47) : Handles p s t r cpu i n := by
  unfold descriptorOK at valid
  split at valid
  · obtain ⟨h, eq⟩ := Bool.and_eq_true_iff.mp valid
    obtain rfl := of_decide_eq_true eq
    obtain ⟨addr, ds⟩ := sharedAddress_ok h
    exact (store_immediate _ addr ds same flags pc quiet.flat allow aligned.1 exec).handles
  · rename_i dst _ d
    obtain ⟨_, rfl⟩ := of_decide_eq_true valid
    change some { s with
      pc := s.pc + BitVec.ofNat 64 n,
      regs := put s.regs dst.number (s.pc + BitVec.ofNat 64 n + d) } = some t at exec
    rw [← pc] at exec
    cases Option.some.inj exec
    exact .done ⟨_, .ret, rfl, rfl, same.put dst _, quiet.flat, flags⟩
  · obtain rfl := of_decide_eq_true valid
    exact relative_call _ same flags pc quiet.flat quiet.shadow allow aligned.2 exec target
  · contradiction

#assert_axioms descriptorOK_sound

end BtcLean.Impl.ISA.X86.Rattle
