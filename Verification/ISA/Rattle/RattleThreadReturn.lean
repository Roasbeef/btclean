import RattleReturnBlock
import RattleCoreCoverage

/-!
  # Returning segments that read the thread guard

  The stack protector reads FS before the ordinary register
  restores. Keep this base through the checked prefix and the
  last ordinary return segment.

  Checked claims:
  * Every return segment preserves an initially matching FS base.
  * A checked Core dispatch extends the same RAM execution by one cycle.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)

set_option maxRecDepth 65536

variable {p : RV64.Permissions} {base fs sp canary ret : Word} {m : Memory}
  {regs r : Nat → Word} {f : Flags}

/-- A checked prefix and its final RET take the same number of cycles with
FS set to the thread base of the linked state. -/
def ThreadReturn (p : RV64.Permissions) (s : State) (post : Nat → State → Prop) : Prop :=
  s.pc.toNat < 2 ^ 47 ∧ ∃ k t, Returns p s (· = t) ∧ Runs true s t k ∧ post k t

variable {s t : State} {post : Nat → State → Prop} {code : Array Byte}
  {off n : Nat} {op : Instruction}

/-- An ordinary segment that does not need FS also works when its input
FS base agrees with the linked state. All of its steps preserve that base. -/
theorem ReturnSegment.thread (h : ReturnSegment p s post) : ThreadReturn p s post := by
  obtain ⟨pc, k, t, _, run, path, done⟩ := h
  refine ⟨pc, k, t, path, ?_, done⟩
  intro d bias initial q ram dial page input
  obtain ⟨data, kept, quiet, rip, regs, flags, fs⟩ := input
  have active := run dial page
    ⟨data, kept, quiet, rip, regs, flags, by intro impossible; contradiction⟩
  apply active.mono
  intro out next reply
  obtain ⟨both, preserve, normal, target, values, obs, _⟩ := reply
  refine ⟨both, preserve, normal, target, values, obs, ?_⟩
  intro _
  rw [path.fsBase, preserve.fs, ← kept.fs]
  exact fs rfl

/-- Both long-mode decoders must accept this whole instruction and agree
on a dispatch rule. A direct CALL cannot use the return-prefix rule. -/
def threadRow (code : Array Byte) (off n : Nat) (op : Instruction) : Bool :=
  decide (decodeAt code off = some (op, n)) &&
  covers coreDispatch code intel off (off + n) op &&
  covers coreDispatch code amd off (off + n) op &&
  match op with
  | .call .. => false
  | _ => true

/-- The fetched bytes and a supported dispatch add one cycle to the
returning execution while keeping the same FS base. -/
theorem ThreadReturn.row (mapped : Mapped base code m)
    (ex : UserSpan p.executable base code.size) (valid : threadRow code off n op = true)
    (allow : Allowed p ⟨base + BitVec.ofNat 64 off, regs, f, m, fs⟩ n op)
    (aligned : Aligned op n ⟨base + BitVec.ofNat 64 off, regs, f, m, fs⟩)
    (exec : execute op n ⟨base + BitVec.ofNat 64 off, regs, f, m, fs⟩ = some t)
    (tail : ThreadReturn p t (fun k u => post (k + 1) u)) :
    ThreadReturn p ⟨base + BitVec.ofNat 64 off, regs, f, m, fs⟩ post := by
  simp only [threadRow, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨dec, first⟩, second⟩, no⟩ := valid
  have noCall : ∀ disp, op ≠ .call disp := by
    intro disp eq
    subst op
    contradiction
  obtain ⟨target, k, u, path, run, done⟩ := tail
  have step := checked_of_decodeAt mapped ex dec allow exec target
  refine ⟨step.pc, k + 1, u, Returns.prepend (.single step) path, ?_, done⟩
  intro d bias initial q ram dial page input
  obtain ⟨back, preserve, quiet, pc, same, flags, thread⟩ := input
  have span := ex.field off n (decodeAt_first dec).2.2.1
  have check : covers coreDispatch code d off (off + n) op = true := by
    rcases dial with rfl | rfl
    · exact first
    exact second
  unfold covers at check
  rw [Array.toList_extract, List.extract_eq_take_drop, Nat.add_sub_cancel_left,
    ← parcels_eq_slice mapped (decodeAt_first dec).2.2.1] at check
  obtain ⟨i, decode, test⟩ := (Option.any_eq_true _ _).mp check
  have covered : coreRules op i = true := by rw [coreRules, test]; rfl
  have effect := core_rules (cpu := d.cpu) covered noCall same flags pc quiet thread
    allow aligned exec target
  change q.rip = base + BitVec.ofNat 64 off at pc
  rw [← pc] at span decode
  have cycle := cycle_ram quiet dial span decode effect page back
  apply cycle.bind (cycles d.cpu k)
  intro out next reply
  obtain ⟨data, ctl, nextPC, values, _, obs⟩ := reply
  refine run dial page ⟨data, preserve.trans ctl, ctl.ordinary quiet, nextPC, values, obs, ?_⟩
  intro _
  rw [execute_fsBase exec, ctl.fs]
  exact thread rfl

#assert_axioms ThreadReturn
#assert_axioms ReturnSegment.thread
#assert_axioms threadRow
#assert_axioms ThreadReturn.row

end BtcLean.Impl.ISA.X86.Rattle
