import RattleTruncatedStore
import BtcLean.Impl.ISA.X86.EvalTruncated

/-!
  # The linked error store in Core EvalScript

  The instruction at +2170 stores the immediate value 15 at RAX.
  Both decoders consume the six bytes from the same mapped region.

  Checked claims:
  * The short region copies the bytes of the linked error handler.
  * One processor cycle and one checked step write the same status.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

private def piece := isa_region coreAMD64EvalScript 2137 44

/-- The linked handler begins at +2137 and ends after its return jump. -/
def badOpcodeCode := piece.val

/-- The handler bytes are the given range of the pinned EvalScript image. -/
theorem badOpcodeCode_eq : badOpcodeCode = region coreAMD64EvalScript 2137 44 := piece.property

/-- The checked decoder and both Rattle decoders agree on the six-byte
store of SCRIPT_ERR_BAD_OPCODE at offset 33 within the handler. -/
theorem badOpcode_decoded :
    decodeAt badOpcodeCode 33 = some (badOpcodeStore, 6) ∧
    covers badOpcodeOK badOpcodeCode intel 33 (33 + 6) badOpcodeStore = true ∧
    covers badOpcodeOK badOpcodeCode amd 33 (33 + 6) badOpcodeStore = true := by
  decide +kernel

private theorem decodedCycle {p : RV64.Permissions} {base fs : Word} {m : Memory}
    {r : Nat → Word} {f : Flags} {code : Array (BitVec 8)} {off n : Nat}
    {op : Instruction} {t : State} (mapped : Mapped base code m)
    (ex : UserSpan p.executable base code.size) (dec : decodeAt code off = some (op, n))
    (a : covers badOpcodeOK code intel off (off + n) op = true)
    (b : covers badOpcodeOK code amd off (off + n) op = true)
    (allow : Allowed p ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ n op)
    (align : Aligned op n ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩)
    (exec : execute op n ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ = some t) :
    Runs false ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ t 1 := by
  intro d bias initial q ram dial page input
  obtain ⟨back, preserve, quiet, pc, regs, flags, _⟩ := input
  have span := ex.field off n (decodeAt_first dec).2.2.1
  have check : covers badOpcodeOK code d off (off + n) op = true := by
    rcases dial with rfl | rfl
    · exact a
    exact b
  unfold covers at check
  rw [Array.toList_extract, List.extract_eq_take_drop, Nat.add_sub_cancel_left,
    ← parcels_eq_slice mapped (decodeAt_first dec).2.2.1] at check
  obtain ⟨i, decode, test⟩ := (Option.any_eq_true _ _).mp check
  change q.rip = base + BitVec.ofNat 64 off at pc
  rw [← pc] at span decode
  have eff := badOpcodeOK_sound (cpu := d.cpu) test regs flags pc quiet.flat allow align exec
  have dispatch := cycle_ram quiet dial span decode eff.handles page back
  refine dispatch.bind (cycles d.cpu 0) ?_
  intro out q' reply
  obtain ⟨data, ctl, next, same, _, obs⟩ := reply
  exact .ret ⟨data, preserve.trans ctl, ctl.ordinary quiet, next, same, obs, by
    intro impossible
    contradiction⟩

/-- One cycle places the four-byte status in the aligned slot and
advances the checked and physical machines to the return jump. -/
theorem badOpcode_step {p : RV64.Permissions} {base fs err : Word} {m : Memory}
    {r : Nat → Word} {f : Flags} (mapped : Mapped base badOpcodeCode m)
    (ex : UserSpan p.executable base badOpcodeCode.size) (rax : r 0 = err)
    (permit : UserSpan p.writable err 4) (aligned : err.toNat % 4 = 0) :
    Segment p ⟨base + 33, r, f, m, fs⟩ (fun k t =>
      k = 1 ∧ t = ⟨base + 39, r, f, storeLE 4 m err 15, fs⟩) := by
  let s : State := ⟨base + 33, r, f, m, fs⟩
  let t : State := ⟨base + 39, r, f, storeLE 4 m err 15, fs⟩
  have addr : memOperand .rax none 0#64 = .mem false (some 0) none 0 0 := rfl
  have allow : Allowed p s 6 badOpcodeStore := by
    simpa [badOpcodeStore, addr, Allowed, Operand.permitted, addressOf, s, rax] using permit
  have align : Aligned badOpcodeStore 6 s := by
    simpa [badOpcodeStore, addr, Aligned, AlignedOperand, addressOf, s, rax] using aligned
  have exec : execute badOpcodeStore 6 s = some t := by
    simp [badOpcodeStore, addr, execute, source, write, addressOf, s, t, rax, BitVec.add_assoc]
  obtain ⟨dec, a, b⟩ := badOpcode_decoded
  have step := checked_of_decodeAt mapped ex dec allow exec (ex.2 39 (by decide +kernel)).1
  exact ⟨step.pc, 1, t, .single step, decodedCycle mapped ex dec a b allow align exec, rfl, rfl⟩

#assert_axioms badOpcodeCode
#assert_axioms badOpcodeCode_eq
#assert_axioms badOpcode_decoded
#assert_axioms badOpcode_step

end BtcLean.Impl.ISA.X86.Rattle
