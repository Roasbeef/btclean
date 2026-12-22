import RattleTrace

/-!
  # Reading a return directly from the processor registers

  Project the common result onto RIP, RSP, RAX and physical memory.
  The initial state has concrete witnesses for every choice of the
  arithmetic flags. The correspondence theorem retains all sixteen
  registers in addition to these public observations.

  Checked claims:
  * All processor completions expose the same caller, stack pointer,
    result word and final user memory.
  * At least one such completion exists.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd.RiscV (readLE)
open _root_.X86.Decode (Dialect)

/-- Every terminal result satisfies a weaker postcondition when it
follows pointwise, without restricting any branch of the computation. -/
theorem RamRun.mono {α : Type} {bias : Nat} {ram : Contents} {t : Prog α}
    {P Q : Contents → α → Prop} (h : RamRun bias P ram t)
    (weaken : ∀ out x, P out x → Q out x) : RamRun bias Q ram t := by
  induction h with
  | ret done => exact .ret (weaken _ _ done)
  | choice _ ih => exact .choice ih
  | any _ ih => exact .any ih
  | translate user _ ih => exact .translate user ih
  | fetch _ ih => exact .fetch ih
  | load _ ih => exact .load ih
  | store _ ih => exact .store ih
  | fence _ ih => exact .fence ih

/-- RET resumes the saved caller, pops eight bytes and exposes the
full Boolean word in RAX. The same RAM supplies the final memory. -/
def Observed (s : State) (out : Memory) (value : Bool) (bias : Nat)
    (ram : Contents) (r : Regs) : Prop :=
  r.rip = readLE s.mem (s.regs 4) 8 ∧ r.gpr.get .rsp = s.regs 4 + 8 ∧
  r.gpr.get .rax = (if value then 1 else 0) ∧ Backs bias ram out

/-- A positive number of complete instructions reaches this observation
for every tested CPU configuration and every starting arithmetic flag. -/
def ProcessorReturn (s : State) (out : Memory) (value : Bool) : Prop :=
  ∃ k, ∀ {d : Dialect} {bias : Nat}, Tested d → bias % pageBytes = 0 →
    ∀ f : _root_.X86.Flags,
      RamRun bias (Observed s out value bias) (ramImage bias s.mem)
        (cycles d.cpu (k + 1) (entryRegs s f))

variable {s : State} {out : Memory} {value tls : Bool} {p : RV64.Permissions}
  {post : State → Prop}

/-- The checked result determines RIP, RSP, RAX and physical memory
after the very same number of cycles across all processor choices. -/
theorem PairedReturn.observe (pair : PairedReturn tls p s post) (unknown : s.flags = .unknown)
    (thread : tls = true → s.fsBase.toNat < 2 ^ 47)
    (result : ∀ t, post t → t.pc = readLE s.mem (s.regs 4) 8 ∧ t.regs 4 = s.regs 4 + 8 ∧
      t.regs 0 = (if value then 1 else 0) ∧ t.mem = out) : ProcessorReturn s out value := by
  obtain ⟨b, t, k, path, _, ret, last, ok, runs⟩ := pair
  have done : Returns p s post := ⟨b, t, path, ret, last, ok⟩
  obtain ⟨pc, sp, answer, mem⟩ := result _ ok
  refine ⟨k, ?_⟩
  intro d bias cpu page f
  have start := realizes_entry s bias f unknown done.pc thread
  apply (runs cpu page start).mono
  intro ram r final
  obtain ⟨back, _, _, ip, regs, _⟩ := final
  exact ⟨ip.trans pc, (regs .rsp (by decide)).trans sp, (regs .rax (by decide)).trans answer,
    mem ▸ back⟩

/-- A concrete outcome exists for either tested CPU and any page-aligned
bias, in addition to the universal return guarantee. -/
theorem ProcessorReturn.result (h : ProcessorReturn s out value) {d : Dialect} {bias : Nat}
    (cpu : Tested d) (page : bias % pageBytes = 0) (f : _root_.X86.Flags) :
    ∃ ram r, Observed s out value bias ram r := by
  obtain ⟨_, run⟩ := h
  exact (run cpu page f).result

#assert_axioms RamRun.mono
#assert_axioms PairedReturn.observe
#assert_axioms ProcessorReturn.result

end BtcLean.Impl.ISA.X86.Rattle
