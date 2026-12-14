import BtcLean.Impl.ISA.RV64.ExecuteSwitchFresh

/-!
  # Completing the Step tokenizer switch on RV64

  Checked claims:
  * The eleven linked word copies lead to the nonterminal return block.
  * With the write barrier disabled, Step clears its temporary,
    fills it with the locking script and installs it in the engine.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}
  {tokens : List Script.Token} {out : Memory} {pk : List UInt8}

/-- Step continues the execution loop on the locking script. -/
theorem continueLocking (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 1164, r, m⟩ (fun t =>
      t.pc = btcdRV64EngineStepBase + 1236 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.mem = m) := by
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, rfl, rfl⟩

/-- Step installs all eleven words of the temporary into the
engine and jumps to its nonterminal return. -/
theorem copyLocking (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (safe : DisjointRead vm 440 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (frame : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (write : Span p.writable vm 440) (align : vm.toNat % 8 = 0)
    (top : r 2 = sp) (saved : readLE m (sp + 248) 8 = vm + 176)
    (src : r 12 = sp + 120) (sep : DisjointRead vm 440 sp 296) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 1074, r, m⟩ (fun t =>
      t.pc = btcdRV64EngineStepBase + 1236 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.mem = copyWords [40, 48, 56, 64, 72, 80] (copyWords [0, 8, 16, 24, 32] m sp vm)
        sp vm) := by
  obtain ⟨⟨pc, a, out⟩, one, start, rsp, tg, dst, ptr, eq⟩ :=
    installFirst mapped ex safe frame aligned write align top saved src sep
  dsimp only at start rsp tg dst ptr eq
  subst pc out
  obtain ⟨⟨pc, b, out⟩, two, reached, rsp', tg', eq'⟩ :=
    installLast (one.mapped mapped ex.2) ex safe frame aligned write align (rsp.trans top)
      dst ptr sep
  dsimp only at reached rsp' tg' eq'
  subst pc out
  obtain ⟨u, ret, addr, stack, thread, same⟩ :=
    continueLocking (r := b) (two.mapped (one.mapped mapped ex.2) ex.2) ex
  exact ⟨u, (one.trans two).trans ret, addr, stack.trans rsp', thread.trans (tg'.trans tg),
    same⟩

/-- The locking script and saved tokenizer pointer determine all
stores from the selected locking header to the ordinary Step epilogue. -/
theorem placeLocking (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (safe : DisjointRead vm 440 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (stackSafe : DisjointRead sp 296 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (frame : Span p.readable sp 296) (store : Span p.writable sp 296)
    (aligned : sp.toNat % 8 = 0)
    (write : Span p.writable vm 440) (align : vm.toNat % 8 = 0)
    (flag : DisjointRead sp 296 btcdRV64Barrier 4)
    (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0) (sep : DisjointRead vm 440 sp 296)
    (top : r 2 = sp) (saved : readLE m (sp + 248) 8 = vm + 176)
    (x : r 5 = 0) (y : r 9 = 0) (z : r 10 = 0) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 982, r, m⟩ (fun t =>
      t.pc = btcdRV64EngineStepBase + 1236 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.mem = installed (readyTemporary m sp (r 7) (r 8) (r 6)) sp vm) := by
  obtain ⟨⟨pc, a, out⟩, clear, addr, regs, eq⟩ :=
    clearTemporary mapped ex stackSafe store aligned top
  dsimp only at addr regs eq
  subst pc a out
  have off := ((flag.storeField 120 88 (by decide)).read_store m 0).trans disabled
  obtain ⟨⟨pc, b, out⟩, fill, ready, rsp, tg, src, mem⟩ :=
    writeTemporary (r := put r 12 (sp + 120)) (clear.mapped mapped ex.2) ex
      stackSafe store aligned flag barrier off top x y z
  dsimp only at ready rsp tg src mem
  subst pc out
  have keeps : readLE (readyTemporary m sp (r 7) (r 8) (r 6)) (sp + 248) 8 = vm + 176 :=
    (readyTemporary_framed _ _ _ _ _ _ _ (DisjointRead.atOffsets _ (by decide))).trans saved
  obtain ⟨u, path, ret, stack, thread, same⟩ :=
    copyLocking (fill.mapped (clear.mapped mapped ex.2) ex.2) ex safe frame aligned write align
      (rsp.trans top) keeps src sep
  exact ⟨u, clear.trans (fill.trans path), ret, stack, thread.trans tg, same⟩

end BtcLean.Impl.ISA.RV64.Execute
