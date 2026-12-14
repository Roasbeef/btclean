import BtcLean.Impl.ISA.X86.EnginePushAccess

/-!
  # Selecting the linked push-only call in x86-64 NewEngine

  The constructor saves the engine pointer, reads the P2SH bit
  back from the engine and inspects the locking script. A nonzero
  embedded hash pointer triggers a push-only scan of the original
  unlocking script when SIGPUSHONLY is off.

  Checked claims:
  * The active P2SH path reaches the length test with the engine
    pointer saved and the original flag word in RDX.
  * A nonzero hash pointer reaches the linked IsPushOnlyScript
    entry with all three slice fields and the return link at +680.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m orig : Memory} {r args : Nat → Word} {f : Flags}
  {sp vm fs script len cap : Word}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x
private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

/-- With P2SH enabled and CLEANSTACK and SIGPUSHONLY disabled,
the saved engine and its flag word lead to the locking length test. -/
theorem reachHash (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (safe : DisjointRead sp 296 btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (write : UserSpan p.writable sp 296) (flag : UserSpan p.readable vm 4)
    (apart : DisjointRead sp 296 vm 4)
    (rsp : r 4 = sp + 8) (dst : r 1 = vm)
    (word : ((readLE m vm 4).truncate 32).zeroExtend 64 = r 2)
    (clean : (r 2).getLsbD 5 = false) (push : (r 2).getLsbD 10 = false)
    (active : (r 2).getLsbD 0 = true) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 418, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewEngineBase + 585 ∧ t.regs = r ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (sp + 184#64) vm) := by
  x86_block mapped
  rw [clean, ite_eq_left (by decide)]
  x86_block mapped
  simp only [zeroAdd, rsp, dst, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  apply continueWrite mapped safe
  · exact Framed.write (by decide) (fun _ _ _ => rfl)
  intro image kept
  x86_block image
  rw [push, ite_eq_left (by decide)]
  x86_block image
  simp only [zeroAdd, addZero, dst]
  refine ⟨flag, ?_⟩
  rw [kept _ _ apart, word, active, ite_eq_right (by decide)]
  refine ⟨?_, _, .refl, rfl, ?_, rfl, rfl⟩
  · dsimp only
    decide
  · funext i
    simp only [put]
    split <;> simp_all only

/-- With SIGPUSHONLY disabled, a matching locking template sends
the original unlocking slice to the linked push-only scan. -/
theorem callPushOnly (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (read : UserSpan p.readable sp 296) (write : UserSpan p.writable sp 296)
    (saved : Spills orig m sp args script len cap)
    (rsp : r 4 = sp + 8) (hash : r 9 ≠ 0) (push : (r 2).getLsbD 10 = false) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 644, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64PushOnlyBase ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = script ∧ t.regs 3 = len ∧ t.regs 1 = cap ∧
      t.mem = storeLE 8 m sp (btcdAMD64NewEngineBase + 680)) := by
  x86_block mapped
  rw [ite_eq_right (by simpa using hash)]
  x86_block mapped
  rw [push, ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, rsp, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd]
  iterate 3 refine ⟨Spend.xSlot read (by decide), ?_⟩
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  rw [BitVec.add_zero]
  refine ⟨?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    saved.ptr, saved.length, saved.capacity, rfl⟩
  dsimp only
  decide

end BtcLean.Impl.ISA.X86.NewEngine
