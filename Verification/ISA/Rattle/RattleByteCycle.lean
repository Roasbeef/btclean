import RattleByteDispatch
import RattleRun
import RattleSignatureGuard
import RattleIntegerRules
import RattleDescriptorRules

/-!
  # Cycles for a byte reader and its scalar guards

  Fetch and data events use the same physical memory. The checker
  admits a byte read, a length comparison, a flag guard, an integer
  test, a frame operation or a previously checked scalar rule.

  Checked claims:
  * The ordinary fetch and single-step checks surround each byte dispatch.
  * Both kinds of comparison produce the observed flags.
  * A checked operation completes a cycle with matching processor state.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

open _root_.X86.Decode (Dialect)

variable {s t : State} {n bias : Nat} {ram : Contents} {r : Regs} {p : RV64.Permissions}
  {d : Dialect} {op : Instruction} {i : Instr} {cpu : CpuModel}

/-- After fetching the exact instruction bytes, Rattle loads the
specified byte from physical RAM. The single-step check preserves the
result for every ordinary starting state. -/
theorem byte_cycle (quiet : Ordinary r) (dial : Tested d)
    (span : UserSpan p.executable r.rip n)
    (decoded : decodeBytes d (parcels s.mem r.rip n) = some i)
    (eff : ByteDispatch p s t r d.cpu i n) (mem : Backs bias ram s.mem) :
    RamRun bias (fun out q => Backs bias out t.mem ∧ Controls r q ∧
      q.rip = t.pc ∧ SameGprs t q ∧ Flat q ∧ SameFlags t.flags q.flags) ram
      (instructionCycle.run d.cpu r) := by
  have len : (parcels s.mem r.rip n).length = n := by simp [parcels]
  have fetch := cycle_fetch (permit := p.executable) quiet dial (by rwa [len]) decoded
  rw [len] at fetch
  obtain ⟨q, a, permission, events, keep, controls, result⟩ := eff
  let post := fun out (q : Regs) => Backs bias out t.mem ∧ Controls r q ∧
    q.rip = t.pc ∧ SameGprs t q ∧ Flat q ∧ SameFlags t.flags q.flags
  have run : RamRun bias (fun out x => post out x.2) ram (instructionCycle ⟨d.cpu, r⟩ r) := by
    refine fetch.realize span mem ((events.bind _).byte_ram permission mem ?_)
    change RamRun _ _ _ (singleStep i r ⟨d.cpu, r⟩ q)
    rw [finish_cycle quiet controls]
    exact .ret ⟨keep.symm ▸ mem, controls, result⟩
  exact run.bind (fun x => .ret x.2) fun _ _ done => .ret done

/-- Check a direct comparison of a 64-bit register and an immediate. -/
def immediateOK (op : Instruction) : Instr → Bool
  | .arithmetic (.cmp .b64 (.reg (.low a) (.imm x))) =>
    decide (a.number < 16 ∧ op = .cmp true (.reg a.number) (.imm x))
  | _ => false

/-- The complete immediate and the value in the named register
determine the same comparison in both interpreters. -/
theorem immediateOK_sound (valid : immediateOK op i = true) (same : SameGprs s r)
    (pc : r.rip = s.pc) (flat : Flat r) (exec : execute op n s = some t) :
    Corresponds p s t r cpu i n := by
  unfold immediateOK at valid
  split at valid
  · rename_i a x
    obtain ⟨ha, rfl⟩ := of_decide_eq_true valid
    cases Option.some.inj exec
    refine ⟨_, .ret, congrArg (· + BitVec.ofNat 64 n) pc, same, flat, rfl, ?_⟩
    change SameFlags (.compare true (s.regs a.number) x) _
    rw [← same _ ha]
    exact compare_test true _ _ _
  · contradiction

/-- Accepted operations have a byte, flag, integer, frame or scalar rule. -/
def spendOK (op : Instruction) (i : Instr) : Bool :=
  byteOK op i || immediateOK op i || guardOK op i || integerOK op i ||
    frameOK op i || coreRegOK op i || descriptorOK op i || covered op i

/-- The permitted small step and a complete processor cycle agree for
every accepted instruction and every resolution of local choices. -/
theorem spend_cycle (valid : spendOK op i = true) (quiet : Ordinary r) (dial : Tested d)
    (span : UserSpan p.executable r.rip n)
    (decoded : decodeBytes d (parcels s.mem r.rip n) = some i)
    (pc : r.rip = s.pc) (regs : SameGprs s r) (flags : SameFlags s.flags r.flags)
    (allow : Allowed p s n op) (aligned : SpendAligned op n s)
    (exec : execute op n s = some t) (target : t.pc.toNat < 2 ^ 47)
    (page : bias % pageBytes = 0) (mem : Backs bias ram s.mem) :
    RamRun bias (fun out q => Backs bias out t.mem ∧ Controls r q ∧
      q.rip = t.pc ∧ SameGprs t q ∧ Flat q ∧ SameFlags t.flags q.flags) ram
      (instructionCycle.run d.cpu r) := by
  simp only [spendOK, Bool.or_eq_true] at valid
  rcases valid with (((((((h | h) | h) | h) | h) | h) | h) | h)
  · exact byte_cycle quiet dial span decoded (byteOK_sound h regs flags pc quiet.flat allow exec) mem
  · exact cycle_ram quiet dial span decoded
      (immediateOK_sound h regs pc quiet.flat exec).handles page mem
  · exact cycle_ram quiet dial span decoded (guardOK_sound h regs pc quiet.flat exec) page mem
  · exact cycle_ram quiet dial span decoded (integerOK_sound h regs pc quiet.flat exec) page mem
  · exact cycle_ram quiet dial span decoded
      (frameOK_sound h regs flags pc quiet.flat allow aligned exec).handles page mem
  · exact cycle_ram quiet dial span decoded (coreRegOK_sound h regs flags pc quiet exec) page mem
  · exact cycle_ram quiet dial span decoded
      (descriptorOK_sound h regs flags pc quiet allow aligned exec target) page mem
  · exact cycle_ram quiet dial span decoded
      (covered_sound h regs flags pc quiet allow aligned.1 exec target) page mem

#assert_axioms byte_cycle
#assert_axioms immediateOK_sound
#assert_axioms spend_cycle

end BtcLean.Impl.ISA.X86.Rattle
