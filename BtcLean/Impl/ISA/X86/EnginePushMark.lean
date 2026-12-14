import BtcLean.Impl.ISA.X86.EnginePushReturn

/-!
  # Recording the x86-64 constructor's P2SH match

  After a successful push-only scan, the constructor reloads the
  engine pointer, writes the P2SH byte and requests the script pair.

  Checked claims:
  * The linked write sets the marker at engine offset 82 to one.
  * The next allocation receives the script-pair type descriptor
    and a pushed return link to NewEngine offset 824.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead readByte)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs : Word}

/-- The sole write to the initialized engine on a P2SH match. -/
def mark (m : Memory) (vm : Word) : Memory := storeLE 1 m (vm + 82) 1

/-- Every byte in the engine is as initialized, except that the
constructor has set its P2SH marker. -/
def Marked (m : Memory) (vm : Word) (r : Nat → Word) : Prop :=
  ∃ before, Initialized before vm r ∧ ∀ (off : Word) (n : Nat), off.toNat + n ≤ 440 →
    readLE m (vm + off) n = readLE (mark before vm) (vm + off) n

/-- The P2SH marker of a marked engine is one. -/
theorem Marked.marker (init : Marked m vm r) : readLE m (vm + 82) 1 = 1 := by
  obtain ⟨before, _, same⟩ := init
  rw [same _ _ (by decide)]
  simp [mark, readByte, storeLE]

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- At the successful push-only return the constructor sets the
P2SH marker, pushes the link to offset 824 and reaches newobject
with the type of the two script headers. -/
theorem markHash (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (safe : DisjointRead vm 440 btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (read : UserSpan p.readable sp 296) (write : UserSpan p.writable sp 296)
    (engine : UserSpan p.writable vm 440)
    (slot : readLE m (sp + 184#64) 8 = vm) (rsp : r 4 = sp + 8) (yes : r 0 = 1) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 680, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewObjectBase ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = btcdAMD64ScriptPairTypeBase ∧
      t.mem = storeLE 8 (mark m vm) sp (btcdAMD64NewEngineBase + 824)) := by
  x86_block mapped
  rw [yes, ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, rsp, BitVec.add_assoc, BitVec.reduceAdd, slot]
  iterate 4 refine ⟨Spend.xSlot read (by decide), ?_⟩
  refine ⟨Spend.xSlot engine (by decide), ?_⟩
  apply continueWrite mapped safe
  · exact Framed.write (by decide) (fun _ _ _ => rfl)
  intro current written
  x86_block current
  x86_block current
  simp only [rsp, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  rw [BitVec.add_zero]
  refine ⟨?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

end BtcLean.Impl.ISA.X86.NewEngine
