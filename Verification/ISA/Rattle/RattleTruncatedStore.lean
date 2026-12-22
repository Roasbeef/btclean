import RattleSegmentRun

/-!
  # Core's four-byte bad-opcode status write

  The failed reader reports SCRIPT_ERR_BAD_OPCODE through the
  address in RAX. The ordinary aligned four-byte store writes
  the same low bytes as the linked little-endian store.

  Checked claims:
  * For every aligned physical placement, Rattle requests precisely
    the four bytes of status 15 at the translated user address.
  * The decoded memory-immediate instruction preserves registers
    and arithmetic flags and has the checked memory effect.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word)

set_option maxRecDepth 65536

private theorem status_store (cpu : CpuModel) (p : Nat) (aligned : p % 4 = 0) :
    Physical.store cpu .ordinary .plain (List.range' p 4) (15#32) =
      .ask (.store .plain (Loc.place (List.range' p 4) (15#64))) (fun _ => .ret ()) := by
  have within : Physical.within 8 p 4 = true := by
    change decide (p % 8 + 4 ≤ 8) = true
    apply decide_eq_true
    omega
  have one : Physical.split cpu .ordinary true ⟨0, List.range' p 4⟩ =
      .ret [⟨0, List.range' p 4⟩] := by
    rw [Physical.split, show (List.range' p 4).headD 0 = p from rfl, List.length_range',
      Physical.tears, Physical.tearing, within]
    rfl
  rw [Physical.store, one]
  rfl

/-- The translated Rattle instruction places the four bytes of 15
into the caller's aligned physical slot before returning. -/
theorem Translates.badOpcode {pre : Prog (Loc × Regs)} {a : Word} {r : Regs}
    (h : Translates pre .write a 4 (fun p => .ret (List.range' p 4, r))) (e : Sem.Env) :
    WritesAt (pre.bind fun x => Sem.store x.1 15#32 e x.2) a 4 15 (.ret ((), r)) := by
  obtain ⟨k, event, ok⟩ := h.bind (fun x => Sem.store x.1 15#32 e x.2)
  refine ⟨k, event, ?_⟩
  intro p hp
  rw [ok p hp]
  change (Physical.store e.cpu .ordinary .plain (List.range' p 4) 15#32).bind
    (fun x => .ret (x, r)) = _
  rw [status_store e.cpu p hp]
  rfl

/-- The linked error store uses the address in RAX and no displacement. -/
def badOpcodeStore : Instruction := .mov false (memOperand .rax none 0) (.imm 15)

/-- The decoded store must have the exact memory width, address,
segment and immediate of the linked error report. -/
def badOpcodeOK (op : Instruction) : Instr → Bool
  | .move (.mov .b32 (.mem ⟨.ds, .regs (some .rax) none, d, .b64⟩ (.imm v))) =>
    decide (d = 0 ∧ v = 15 ∧ op = badOpcodeStore)
  | _ => false

/-- A matched status write requests the checked four-byte store
and leaves all ordinary registers and flags unchanged. -/
theorem badOpcodeOK_sound {p : RV64.Permissions} {s t : State} {r : Regs}
    {cpu : CpuModel} {n : Nat} {op : Instruction} {i : Instr}
    (valid : badOpcodeOK op i = true) (same : SameGprs s r) (flags : SameFlags s.flags r.flags)
    (pc : r.rip = s.pc) (flat : Flat r) (allow : Allowed p s n op)
    (aligned : Aligned op n s) (exec : execute op n s = some t) :
    Corresponds p s t r cpu i n := by
  unfold badOpcodeOK at valid
  split at valid
  · obtain ⟨rfl, rfl, rfl⟩ := of_decide_eq_true valid
    cases Option.some.inj exec
    let u := { r with rip := r.rip + BitVec.ofNat 64 n }
    have span : UserSpan p.writable (memOffset s .rax none 0) 4 := allow.2
    have low : LowAddress .rax none := ⟨by decide, by simp⟩
    have events := (translated_operand (r := u) (s := s) (seg := .ds) ⟨cpu, r⟩ .write
      same low flat (.inl rfl) (.inl rfl) span aligned.1).badOpcode ⟨cpu, r⟩
    exact ⟨_, .write span (.inl rfl) aligned.1 events .ret,
      congrArg (· + BitVec.ofNat 64 n) pc, same, flat, rfl, flags⟩
  contradiction

#assert_axioms Translates.badOpcode
#assert_axioms badOpcodeStore
#assert_axioms badOpcodeOK
#assert_axioms badOpcodeOK_sound

end BtcLean.Impl.ISA.X86.Rattle
