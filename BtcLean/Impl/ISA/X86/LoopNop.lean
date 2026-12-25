import BtcLean.Impl.ISA.LoopCells
import BtcLean.Impl.ISA.X86.GoBlocks
import BtcLean.Impl.ISA.X86.LoopInline
/-!
  # The opcodes without an effect on x86-64

  OP_NOP, OP_NOP1 and OP_NOP4 to OP_NOP10 share one block. For the upgradable
  no-ops the block tests a policy flag, and that flag is not a consensus flag.

  Checked claim: the dispatcher returns nil for these nine opcodes and keeps
  the state of the Script rule.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Opcode)

set_option maxRecDepth 65536

/-- The dispatcher is at the offset `off` with nil in RAX and this memory. -/
def NilAt (off : Nat) (sp g : Word) (m : Memory) (t : State) : Prop :=
  Runs (btcdAMD64DispatchOpcodeBase + word off) sp g t ∧ t.regs 0 = 0 ∧ t.mem = m

variable {j : Job} {lib : Library} {op : UInt8} {v : Visit} {s : State}

private theorem nops : ∀ op ∈ [(97 : UInt8), 176, 179, 180, 181, 182, 183, 184, 185],
    leaf op = 2699 ∧ (Opcode.ofByte op = .nop ∨ Opcode.ofByte op = .upgradableNop) := by
  decide +kernel

/-- The policy bit that forbids the upgradable no-ops is clear. -/
theorem nop_bit (flags : BtcLean.Script.Flags) : (Spend.flagWord flags).getLsbD 2 = false := by
  cases flags
  decide +revert +kernel

/-- The dispatcher returns nil for the opcodes without an effect. -/
theorem dispatch_nop (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (one : op ∈ [(97 : UInt8), 176, 179, 180, 181, 182, 183, 184, 185]) :
    Handles (j.under 104) lib btcdAMD64DispatchOpcodeBase dispatchArgs op := by
  obtain ⟨at_, kind⟩ := nops op one
  refine dispatch_inline known at_ fun v s same h => ?_
  have engine := h.given.holds.engine
  have code := (known _ _ h.given.extra).code
  have text := code.2.2
  have ex := code.1
  dsimp only at text ex
  have vm := h.args.1
  have flags : readLE s.mem j.pl.vm 4 = Spend.flagWord j.ctx.flags := engine.flags
  have read : UserSpan j.p.readable j.pl.vm 4 := by
    have := h.user.read (engine.read.field 0 4 (by decide))
    rwa [BitVec.add_zero] at this
  obtain ⟨q, eq⟩ : ∃ q, v.a.sp - word 104 = q := ⟨_, rfl⟩
  have rest (r : Nat → Word) (f : Flags) (same : ∀ k, k ≠ 2 → r k = s.regs k) :
      CheckedArrives j.p ⟨btcdAMD64DispatchOpcodeBase + 2805, r, f, s.mem, s.fsBase⟩
        (NilAt 2812 q v.g s.mem) := by
    x86_block text 2812
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, (same 4 (by decide)).trans (h.run.stack.trans eq),
      (same 14 (by decide)).trans h.run.thread, (same 46 (by decide)).trans h.run.low,
      (same 47 (by decide)).trans h.run.high⟩, rfl, rfl⟩
  have test (r : Nat → Word) (f : Flags) (same : ∀ k, k ≠ 2 → r k = s.regs k) :
      CheckedArrives j.p ⟨btcdAMD64DispatchOpcodeBase + 2712, r, f, s.mem, s.fsBase⟩
        (NilAt 2812 q v.g s.mem) := by
    x86_block text 2805
    x86_norm [(same 0 (by decide)).trans vm, flags, Spend.flagWord_loaded, nop_bit]
    refine ⟨read, ?_⟩
    simp only [Bool.not_false, ↓reduceIte]
    exact rest _ _ fun k ne => by simp only [put_apply, ne, ↓reduceIte, same k ne]
  have run : CheckedArrives j.p s (NilAt 2812 q v.g s.mem) := by
    refine from_pc h.run.pc ?_
    x86_block text 2712 2805
    split
    · exact test _ _ fun _ _ => rfl
    x86_block text 2712 2805
    split
    · exact rest _ _ fun k ne => by simp only [put_apply, ne, ↓reduceIte]
    · exact test _ _ fun k ne => by simp only [put_apply, ne, ↓reduceIte]
  refine .block run fun t ⟨run, nil, mem⟩ => .done ⟨2812, 0, by decide +kernel, eq ▸ run, ?_⟩
  have rule : opcodeRule j.ctx v.op v.data.bytes v.next v.st = .ok v.st := by
    subst same
    rcases kind with kind | kind <;>
      · refine (h.given.executed (by rw [kind]; rfl)).2.trans ?_
        rw [kind]
        rfl
  rw [rule, nil, mem]
  exact Given.finish (j := j.under 104)
    (GoSpent.refl.wider (rs := []) (fun _ no => nomatch no) (Nat.zero_le _)) h.given.holds

end BtcLean.Impl.ISA.X86.Loop
