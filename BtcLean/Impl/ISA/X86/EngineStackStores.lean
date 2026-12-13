import BtcLean.Impl.ISA.X86.EngineStackCall
import BtcLean.Impl.ISA.RV64.EngineStackStores

/-!
  # Stack headers in the x86-64 Go constructor

  The main and alternate stacks use distinct fields of the engine.
  Each allocation returns its pointer in RAX. With the write barrier
  disabled the constructor stores that pointer without a helper call.

  Checked claims:
  * The initial stacks have length zero and capacities 1003 and 1000.
  * With WITNESS off the next branch reaches tokenizer selection.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (stackStores)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {f : Flags} {m : Memory} {sp vm fs : Word}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

local macro "installStack " mapped:ident safe:ident rsp:ident slot:ident frame:ident
    write:ident barrier:ident flag:ident disabled:ident : tactic =>
  `(tactic|
    (x86_block $mapped
     simp only [zeroAdd, $rsp:term, BitVec.add_assoc, BitVec.reduceAdd]
     refine ⟨Spend.xSlot $frame (by decide), ?_⟩
     rw [$slot:term]
     iterate 2
       refine ⟨Spend.xSlot $write (by decide), ?_⟩
       x86_engine_store $mapped $safe
       simp (config := { failIfUnchanged := false }) only [zeroAdd]
     rename_i image both
     refine ⟨$barrier, ?_⟩
     erw [both _ _ $flag, $disabled:term]
     rw [ite_eq_left (by decide)]
     x86_block image
     simp only [zeroAdd]
     refine ⟨Spend.xSlot $write (by decide), ?_, _, .refl, rfl, $rsp, rfl, rfl, rfl, rfl,
       rfl, rfl, rfl⟩
     dsimp only
     decide))

/-- The main stack receives the pointer from RAX, with length zero
and capacity 1003. -/
theorem installMain (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (safe : DisjointRead vm 440 btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (flag : DisjointRead vm 440 btcdAMD64Barrier 4)
    (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (frame : UserSpan p.readable sp 296) (write : UserSpan p.writable vm 440)
    (slot : readLE m (sp + 184#64) 8 = vm) (rsp : r 4 = sp + 8) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 1447, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewEngineBase + 1512 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 2 = vm ∧ t.mem = stackStores m vm 288 (r 0) 1003) := by
  have initial : Framed m m vm 440 := fun _ _ _ => rfl
  installStack mapped safe rsp slot frame write barrier flag disabled

/-- The alternate stack receives the pointer from RAX, with length zero
and capacity 1000. -/
theorem installAlt (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (safe : DisjointRead vm 440 btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (flag : DisjointRead vm 440 btcdAMD64Barrier 4)
    (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (frame : UserSpan p.readable sp 296) (write : UserSpan p.writable vm 440)
    (slot : readLE m (sp + 184#64) 8 = vm) (rsp : r 4 = sp + 8) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 1531, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewEngineBase + 1596 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 3 = vm ∧ t.mem = stackStores m vm 320 (r 0) 1000) := by
  have initial : Framed m m vm 440 := fun _ _ _ => rfl
  installStack mapped safe rsp slot frame write barrier flag disabled

/-- With WITNESS disabled the flag test branches to tokenizer selection. -/
theorem skipWitness (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (flag : UserSpan p.readable vm 4) (off : (readLE m vm 4).getLsbD 12 = false)
    (ptr : r 3 = vm) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 1596, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewEngineBase + 1724 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 3 = vm ∧ t.mem = m) := by
  x86_block mapped
  simp only [zeroAdd, ptr, show vm + 0 = vm from BitVec.add_zero _]
  refine ⟨flag, ?_⟩
  rw [Next.readFour, off, ite_eq_left (by decide)]
  refine ⟨?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ptr, rfl⟩
  dsimp only
  decide

end BtcLean.Impl.ISA.X86.NewEngine
