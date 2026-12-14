import BtcLean.Impl.ISA.X86.EnginePushReach
import BtcLean.Impl.ISA.X86.EngineResult

/-!
  # The x86-64 constructor's non-push error

  A false IsPushOnlyScript result in the active P2SH branch
  selects a fixed descriptor. The constructor calls convT to
  box that descriptor and returns its pointer with a nil engine.

  Checked claims:
  * The linked code stores error number 48, the description
    pointer and length, then pushes the link to offset 775.
  * After conversion the constructor restores the caller and
    returns a nil engine and the linked error interface.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (errorType)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {sp fs bp ra : Word}

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w

/-- The constructor reaches the conversion helper with the linked
error type and three-word non-push value. The caller slots survive. -/
theorem requestPushError (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (safe : DisjointRead sp 296 btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (write : UserSpan p.writable sp 296) (stack : r 4 = sp + 8) (no : r 0 = 0) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 680, r, f, m, fs⟩ (fun s =>
      s.pc = btcdAMD64ConvTBase ∧ s.regs 4 = sp ∧ s.regs 5 = r 5 ∧
      s.regs 14 = r 14 ∧ s.fsBase = fs ∧ s.regs 46 = r 46 ∧ s.regs 47 = r 47 ∧
      s.regs 0 = errorType btcdAMD64ErrorITab ∧ s.regs 3 = sp + 128 ∧
      Framed m s.mem sp 296 ∧ readLE s.mem sp 8 = btcdAMD64NewEngineBase + 775 ∧
      readLE s.mem (sp + 192) 8 = readLE m (sp + 192) 8 ∧
      readLE s.mem (sp + 200) 8 = readLE m (sp + 200) 8 ∧
      Spend.ErrorAt s.mem (sp + 128) 48 0xacd1ab 35) := by
  have initial : Framed m m sp 296 := fun _ _ _ => rfl
  x86_block mapped
  rw [no, ite_eq_left (by decide)]
  x86_block mapped
  iterate 3
    simp (config := { failIfUnchanged := false }) only [zeroAdd, stack, BitVec.add_assoc,
      BitVec.reduceAdd]
    refine ⟨Spend.xSlot write (by decide), ?_⟩
    x86_engine_store mapped safe
  simp only [zeroAdd, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  apply continueWrite mapped safe
  · exact Framed.write (by decide) (by assumption)
  intro final done
  refine ⟨by change btcdAMD64ConvTBase.toNat < 2 ^ 47; decide, _, .refl, rfl,
    BitVec.add_zero _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, done, ?_, ?_⟩
  · dsimp only
    rw [BitVec.add_zero]
    exact Scan.read_eight ..
  dsimp only
  simp (disch := decide) only [Spend.ErrorAt, BitVec.add_assoc, BitVec.ofNat_eq_ofNat,
    BitVec.reduceAdd, DisjointRead.read_field, Scan.read_eight, true_and]
  decide

/-- From the conversion response, the checked epilogue returns a
nil engine, the linked error table and the converted data pointer. -/
theorem leavePushError (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (read : UserSpan p.readable sp 296) (stack : r 4 = sp + 8)
    (saved : readLE m (sp + 192) 8 = bp)
    (address : readLE m (sp + 200) 8 = ra) (canonical : ra.toNat < 2 ^ 47) :
    RunToRet (some p) ⟨btcdAMD64NewEngineBase + 775, r, f, m, fs⟩ (fun t =>
      t.pc = ra ∧ t.regs 4 = sp + 208 ∧ t.regs 5 = bp ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧
      t.regs 0 = 0 ∧ t.regs 3 = btcdAMD64ErrorITabBase ∧ t.regs 1 = r 0) := by
  have exec : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size) :=
    Need.some.mpr ex
  x86_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceAdd]
  have target : (readLE m (sp + 200) 8).toNat < 2 ^ 47 := by rwa [address]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), target, address, rfl, saved⟩

end BtcLean.Impl.ISA.X86.NewEngine
