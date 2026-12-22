import RattleMemoryEvents
import RattleDecisions

/-!
  # Memory effects of an x86 dispatch

  Each request is an actual node of Rattle's program tree. Reads and
  writes consume the two events for translation and data access under a
  successful aligned page mapping. The byte permissions apply to the
  current virtual memory. A write changes that memory for all subsequent
  events, including instruction fetches by the caller.

  Checked claims:
  * Control preservation composes across instructions.
  * The processor stays in the flat user regime with the same shadow stack status.
  * No event changes virtual bytes outside the permitted write set.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- A completed instruction returns registers after a finite sequence
of permitted memory requests and instruction-stream fences. -/
inductive Effects (p : RV64.Permissions) :
    Memory → Prog (Unit × Regs) → Memory → Regs → Prop where
  /-- A completed program returns all registers and keeps memory unchanged. -/
  | ret {m : Memory} {q : Regs} : Effects p m (.ret ((), q)) m q
  /-- Discard rewritten instruction bytes before continuing. -/
  | fence {m last : Memory} {next : Prog (Unit × Regs)} {q : Regs}
      (tail : Effects p m next last q) :
      Effects p m (.ask (.fence .discardRewritten) (fun _ => next)) last q
  /-- A permitted read supplies bytes from the current memory. -/
  | read {m last : Memory} {tree next : Prog (Unit × Regs)} {a : Word} {n : Nat} {q : Regs}
      (span : UserSpan p.readable a n) (width : n = 4 ∨ n = 8) (aligned : a.toNat % n = 0)
      (events : ReadsAt tree m a n next)
      (tail : Effects p m next last q) : Effects p m tree last q
  /-- A permitted store replaces only the requested bytes. -/
  | write {m last : Memory} {tree next : Prog (Unit × Regs)} {a v : Word} {n : Nat} {q : Regs}
      (span : UserSpan p.writable a n) (width : n = 4 ∨ n = 8) (aligned : a.toNat % n = 0)
      (events : WritesAt tree a n v next)
      (tail : Effects p (storeLE n m a v) next last q) : Effects p m tree last q

/-- The instruction changes only RIP, the GPRs and the arithmetic flags. -/
def Controls (r q : Regs) : Prop :=
  q = { r with rip := q.rip, gpr := q.gpr, flags := q.flags }

variable {r q u : Regs}

/-- Leaving all other state fixed composes across instructions. -/
theorem Controls.trans (a : Controls r q) (b : Controls q u) : Controls r u := by
  unfold Controls at *
  calc
    _ = _ := b
    _ = _ := congrArg (fun x : Regs => { x with rip := u.rip, gpr := u.gpr, flags := u.flags }) a

/-- Changes to the integer state preserve the flat execution regime. -/
theorem Controls.flat (h : Controls r q) (mode : Flat r) : Flat q := by
  rw [show q = _ from h]
  exact mode

/-- Changes to the integer state preserve the shadow stack setting. -/
theorem Controls.shadow (h : Controls r q) : q.shadowActive = r.shadowActive :=
  by rw [show q = _ from h]; rfl

/-- Every comparison that btclean can observe has the same Boolean result
in Rattle. Untracked flags impose no condition. -/
def SameFlags (f : Flags) (g : _root_.X86.Flags) : Prop :=
  ∀ (c : Cond) (take : Bool), f.test (Encode.condCode c) = some take → c.holds g = take

/-- A dispatch after decoding `n` bytes consumes only permitted events
and reaches a state agreeing on memory, PC, GPRs and observable flags. -/
def Corresponds (p : RV64.Permissions) (s t : State) (r : Regs) (cpu : CpuModel)
    (i : Instr) (n : Nat) : Prop :=
  ∃ q, Effects p s.mem (i.dispatch ⟨cpu, r⟩ { r with rip := r.rip + BitVec.ofNat 64 n }) t.mem q ∧
    q.rip = t.pc ∧ SameGprs t q ∧ Flat q ∧ Controls r q ∧ SameFlags t.flags q.flags

/-- An explicit memory operand starts at a multiple of its access width. -/
def AlignedOperand (s : State) (width : Nat) : Operand → Prop
  | .reg _ | .imm _ => True
  | .rip d => (s.pc + d).toNat % width = 0
  | .mem f b i k d => (addressOf s f b i k d).toNat % width = 0

/-- MOV, CMP and SUB require natural alignment of memory operands. RET needs
an aligned saved address. This restriction applies only to this fragment. -/
def Aligned (op : Instruction) (n : Nat) (s : State) : Prop :=
  let fall := { s with pc := s.pc + BitVec.ofNat 64 n }
  match op with
  | .mov w x y | .cmp w x y | .sub w x y =>
    let bytes := if w then 8 else 4
    AlignedOperand fall bytes x ∧ AlignedOperand fall bytes y
  | .ret => (s.regs 4).toNat % 8 = 0
  | _ => True

/-- A completed dispatch leaves every non-writable byte unchanged. -/
theorem Effects.frame {p : RV64.Permissions} {m last : Memory}
    {tree : Prog (Unit × Regs)} {x : Word}
    (h : Effects p m tree last q) (out : ¬p.writable x) : last x = m x := by
  induction h with
  | ret => rfl
  | fence _ ih | read _ _ _ _ _ ih => exact ih
  | write span _ _ _ _ ih => exact ih.trans (span.store out _ _)

#assert_axioms Controls.trans
#assert_axioms Controls.flat
#assert_axioms Controls.shadow
#assert_axioms Effects.frame

end BtcLean.Impl.ISA.X86.Rattle
