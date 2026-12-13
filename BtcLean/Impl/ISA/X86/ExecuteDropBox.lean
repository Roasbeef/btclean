import BtcLean.Impl.ISA.X86.ExecuteDrop
import BtcLean.Impl.ISA.X86.EngineResult

/-!
  # Boxing the x86-64 DropN error for an empty alternate stack

  The count-zero branch saves Step's base pointer, constructs the
  error locally and calls the linked conversion helper. The return
  uses the two links written by CALL.

  Checked claims:
  * DropN supplies code 28 and the linked string header to convT.
  * After conversion the method returns the interface in AX and BX,
    restores the saved frame pointer and pops the caller's link.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (errorType)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp fs bp ra : Word} {f : Flags}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- At convT the stack holds the helper link, the three-word error
and the saved base pointer. The caller's link lies beyond the writes. -/
def DropRequest (m : Memory) (sp fs bp g : Word) (s : State) : Prop :=
  s.pc = btcdAMD64ConvTBase ∧ s.regs 4 = sp + 56 ∧ s.regs 14 = g ∧ s.fsBase = fs ∧
  s.regs 46 = 0 ∧ s.regs 47 = 0 ∧ s.regs 0 = errorType btcdAMD64ErrorITab ∧
  s.regs 3 = sp + 88 ∧ Framed m s.mem sp 120 ∧
  readLE s.mem (sp + 56) 8 = btcdAMD64DropNBase + 76 ∧
  readLE s.mem (sp + 112) 8 = bp ∧ Spend.ErrorAt s.mem (sp + 88) 28 0xad7d6f 46

/-- With a zero count the linked method checks the guard and calls
the conversion helper with a local error 28. -/
theorem requestDrop (mapped : Mapped btcdAMD64DropNBase btcdAMD64DropN m)
    (ex : UserSpan p.executable btcdAMD64DropNBase btcdAMD64DropN.size)
    (safe : DisjointRead sp 440 btcdAMD64DropNBase btcdAMD64DropN.size)
    (write : UserSpan p.writable sp 440)
    (top : r 4 = sp + 120) (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 120).toNat)
    (lo : r 46 = 0) (hi : r 47 = 0) (empty : r 3 = 0) :
    CheckedArrives p ⟨btcdAMD64DropNBase, r, f, m, fs⟩ (DropRequest m sp fs (r 5) (r 14)) := by
  have initial : Framed m m sp 440 := fun _ _ _ => rfl
  x86_block mapped
  simp only [zeroAdd, top]
  refine ⟨guard, ?_⟩
  rw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  x86_execute_store mapped safe write
  rename_i image written
  rw [empty, ite_eq_left (by decide)]
  x86_block image
  simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  x86_execute_store mapped safe write
  simp only [zeroAdd, BitVec.reduceAdd]
  x86_execute_store mapped safe write
  simp only [zeroAdd, BitVec.reduceAdd]
  x86_execute_store mapped safe write
  simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, lo, hi, rfl,
    rfl, ?_, ?_⟩
  · dsimp only
    decide
  · iterate 5
      apply Framed.write
      · decide
    exact fun _ _ _ => rfl
  simp (disch := decide) only [Spend.ErrorAt, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.ofNat_eq_ofNat, DisjointRead.read_field, Scan.read_eight]
  trivial

/-- The conversion result becomes the data pointer of the returned
error interface. DropN restores BP and returns to the saved PC. -/
theorem leaveDrop (mapped : Mapped btcdAMD64DropNBase btcdAMD64DropN m)
    (ex : UserSpan p.executable btcdAMD64DropNBase btcdAMD64DropN.size)
    (stack : r 4 = sp + 64) (saved : readLE m (sp + 112) 8 = bp)
    (address : readLE m (sp + 120) 8 = ra) (canonical : ra.toNat < 2 ^ 47)
    (read : UserSpan p.readable sp 440) :
    RunToRet (some p) ⟨btcdAMD64DropNBase + 76, r, f, m, fs⟩ (fun t =>
      t.pc = ra ∧ t.regs 4 = sp + 128 ∧ t.regs 5 = bp ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧
      t.regs 0 = btcdAMD64ErrorITabBase ∧ t.regs 3 = r 0) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64DropNBase btcdAMD64DropN.size) :=
    Need.some.mpr ex
  x86_block mapped
  rw [stack, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
  have target : (readLE m (sp + 120) 8).toNat < 2 ^ 47 := by rwa [address]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), target, address, rfl, saved⟩

end BtcLean.Impl.ISA.X86.Execute
