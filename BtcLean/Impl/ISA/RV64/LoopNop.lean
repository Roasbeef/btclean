import BtcLean.Impl.ISA.RV64.LoopBlockFrame
import BtcLean.Impl.ISA.Spend.SignatureParse

/-!
  # The opcodes without an effect on RV64

  OP_NOP returns at once. The upgradable no-ops OP_NOP1 and OP_NOP4 to OP_NOP10
  first test a policy flag, and that flag is not a consensus flag.

  Checked claim: the dispatcher returns nil for these nine opcodes and keeps
  the state of the Script rule.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Handler (home)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context Opcode)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {op : UInt8}

/-- The policy bit that forbids the upgradable no-ops is clear. -/
theorem flagWord_nops (flags : Script.Flags) : Spend.flagWord flags &&& 4 = 0 := by
  cases flags
  decide +revert +kernel

private theorem nops : ∀ i : Fin 7, leaf (UInt8.ofNat (179 + i)) = 2962 ∧
    Opcode.ofByte (UInt8.ofNat (179 + i)) = .upgradableNop := by decide +kernel

/-- An opcode without an effect keeps the main stack. -/
theorem nop_rule (ctx : Context) (h : Opcode.ofByte op = .nop ∨ Opcode.ofByte op = .upgradableNop) :
    OnStack ctx op fun _ stack => .ok stack := by
  rw [OnStack]
  rcases h with h | h <;> rw [h] <;> exact ⟨rfl, fun _ _ _ => rfl⟩

/-- The dispatcher returns nil for OP_NOP. -/
theorem dispatch_nop (known : ∀ I m, j.extra I m → Dispatches j.p I m) :
    Runs (j.under 104) lib btcdRV64DispatchOpcodeBase dispatchArgs 97 := by
  refine dispatch_inline known (off := 3044) (by decide +kernel) ?_
  rintro v ⟨_, r, m⟩ op ⟨pc, sp, g, ⟨q, _, all⟩, given⟩
  dsimp only at pc sp g all given
  subst pc
  obtain ⟨items, eq, stack, few⟩ := given.mainItems
  have b := open_frame given
  have nil : r 10 = 0 := by
    rw [all 10 (by decide), settled, op,
      show (landing 97).2.lookup 10 = some 0 by decide +kernel]
    rfl
  exact .done (.stack (back := 3044) (by decide +kernel) rfl sp g rfl b rfl given
    (nop_rule _ (.inl (by rw [op]; decide))) nil
    (b.idle (j := j.under 104) (Nat.zero_le _) eq stack))

/-- The dispatcher returns nil for the upgradable no-ops. -/
theorem dispatch_upgradable (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (one : op = 176 ∨ 179 ≤ op.toNat ∧ op.toNat ≤ 185) :
    Runs (j.under 104) lib btcdRV64DispatchOpcodeBase dispatchArgs op := by
  have table : leaf op = 2962 ∧ Opcode.ofByte op = .upgradableNop := by
    rcases one with rfl | ⟨low, high⟩
    · decide +kernel
    have := nops ⟨op.toNat - 179, by omega⟩
    rwa [show 179 + (op.toNat - 179) = op.toNat by omega, UInt8.ofNat_toNat] at this
  refine dispatch_inline known table.1 ?_
  rintro v ⟨_, r, m⟩ rfl ⟨pc, sp, g, regs, given⟩
  dsimp only at pc sp g regs given
  subst pc
  have h := known _ _ given.extra
  have self := (regs.same (by rintro e; rw [e] at table; revert table; decide)
    (by rintro e; rw [e] at table; revert table; decide)).1
  obtain ⟨items, eq, stack, few⟩ := given.mainItems
  have b := open_frame given
  have engine : Engine j.p v.I j.ctx j.pl m := given.holds.engine
  have run : CheckedArrives j.p ⟨btcdRV64DispatchOpcodeBase + word 2962, r, m⟩ fun t =>
      t.pc = btcdRV64DispatchOpcodeBase + word 3044 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
        t.regs 10 = 0 ∧ t.mem = m := by
    refine region_enter (isa_region btcdRV64DispatchOpcode 2962 82).property h.code.2.2
      h.code.1 (by decide) rfl fun site eq mapped ex => ?_
    rv_block mapped
    rw [self, engine.flags, flagWord_nops]
    refine ⟨⟨by have := engine.lined.1; omega, by have := engine.read.1; omega,
      fun i lt => engine.read.2 i (by omega)⟩, ?_⟩
    rw [ite_eq_left (by decide)]
    rv_block mapped 82
    subst eq
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl⟩
  refine .block run fun t ⟨pc, sp1, g1, nil, mem⟩ => .done ?_
  exact .stack (back := 3044) (by decide +kernel) pc (sp1.trans sp) (g1.trans g) mem b rfl given
    (nop_rule _ (.inr table.2)) nil (b.idle (j := j.under 104) (Nat.zero_le _) eq stack)

end BtcLean.Impl.ISA.RV64.Loop
