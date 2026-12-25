import BtcLean.Impl.ISA.RV64.BuildWitnessNative
import BtcLean.Impl.ISA.X86.BuildWitnessCall
import BtcLean.Impl.ISA.X86.ProgramFound

/-!
  # The x86-64 witness helper on a native witness program

  With an empty unlocking script and a locking script that is a witness program,
  buildWitnessProgram stores the version and the program in the engine and
  returns a nil error. It does not use the witness.

  Checked claims:
  * The helper reads the locking script twice, once to test it and once to take
    it apart.
  * The engine then holds the version and the program, which is a part of the
    locking script.
-/

namespace BtcLean.Impl.ISA.X86.BuildWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead Apart)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.BuildWitness (stored)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {f : Flags} {m : Memory}
  {sp vm data cap bp ra fs : Word}
  {bytes : List UInt8}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- After a positive test with an empty unlocking script, the helper takes the
locking script apart. -/
theorem callExtract
    (mapped : Mapped btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram m)
    (ex : UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size)
    (read : UserSpan p.readable sp 161) (write : UserSpan p.writable sp 161)
    (stack : r 4 = sp + 8) (yes : r 0 = 1) (empty : readLE m (sp + 120#64) 8 = 0)
    (nonnull : data ≠ 0)
    (ptr : readLE m (sp + 136#64) 8 = data) (len : readLE m (sp + 144#64) 8 = word bytes.length)
    (room : readLE m (sp + 152#64) 8 = cap) :
    CheckedArrives p ⟨btcdAMD64BuildWitnessProgramBase + 84, r, f, m, fs⟩ (fun s =>
      s.pc = btcdAMD64ExtractWitnessProgramInfoBase ∧ s.regs 4 = sp ∧
      s.regs 5 = r 5 ∧ s.regs 14 = r 14 ∧ s.fsBase = fs ∧ s.regs 46 = r 46 ∧ s.regs 47 = r 47 ∧
      s.regs 0 = data ∧ s.regs 3 = word bytes.length ∧ s.regs 1 = cap ∧
      s.mem = storeLE 8 m sp (btcdAMD64BuildWitnessProgramBase + 605)) := by
  x86_block mapped
  rw [yes, ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [empty, ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd]
  iterate 4 refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ptr, len, room]
  x86_block mapped
  rw [ite_eq_left (by simpa using nonnull)]
  x86_block mapped
  have top : r 4 - 8 = sp := by rw [stack]; exact BitVec.add_sub_cancel _ _
  simp only [top]
  refine ⟨by simpa using write.field 0 8 (by decide),
    by change btcdAMD64ExtractWitnessProgramInfoBase.toNat < 2 ^ 47; decide,
    _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The helper stores the program in the engine and returns a nil error. -/
theorem storeProgram
    (mapped : Mapped btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram m)
    (ex : UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size)
    (safe : DisjointRead vm 440 btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size)
    (read : UserSpan p.readable sp 161) (stack : r 4 = sp + 8)
    (write : UserSpan p.writable vm 440)
    (recv : readLE m (sp + 104#64) 8 = vm) (saved : readLE m (sp + 88#64) 8 = bp)
    (link : readLE m (sp + 96#64) 8 = ra) (canonical : ra.toNat < 2 ^ 47)
    (apart : DisjointRead vm 440 sp 161) (nil : r 6 = 0 ∧ r 8 = 0)
    (flag : UserSpan p.readable btcdAMD64Barrier 4) (off : readLE m btcdAMD64Barrier 4 = 0)
    (away : DisjointRead vm 440 btcdAMD64Barrier 4) :
    RunToRet (some p) ⟨btcdAMD64BuildWitnessProgramBase + 605, r, f, m, fs⟩ (fun t =>
      t.pc = ra ∧ t.regs 4 = sp + 104 ∧ t.regs 5 = bp ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 0 ∧ t.regs 3 = 0 ∧
      t.mem = stored m vm (r 0) (r 3) (r 1) (r 7)) := by
  have exec : Need (some p) (fun p => UserSpan p.executable btcdAMD64BuildWitnessProgramBase
      btcdAMD64BuildWitnessProgram.size) := Need.some.mpr ex
  have start : Framed m m vm 440 := fun _ _ _ => rfl
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [recv]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have one : Framed m (storeLE 8 m (vm + 384) (r 0)) vm 440 := start.write (by decide)
  have code := one.mapped safe mapped
  x86_block code
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have two := one.write (off := 400) (v := r 1) (width := 8) (by decide)
  have code := two.mapped safe mapped
  x86_block code
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have three := two.write (off := 408) (v := r 7) (width := 8) (by decide)
  have code := three.mapped safe mapped
  x86_block code
  rw [show btcdAMD64BuildWitnessProgramBase + (631#64 + (7#64 + 8690674)) = btcdAMD64Barrier from
    rfl, three _ _ away, off, ite_eq_left (by decide)]
  refine ⟨flag, ?_⟩
  x86_block code
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have four := three.write (off := 392) (v := r 3) (width := 8) (by decide)
  have code := four.mapped safe mapped
  x86_block code
  simp only [stack, BitVec.add_assoc, BitVec.reduceAdd]
  have slot {off : Word} (fits : off.toNat + 8 ≤ 161) :
      readLE (stored m vm (r 0) (r 3) (r 1) (r 7)) (sp + off) 8 = readLE m (sp + off) 8 :=
    four _ _ (by simpa using apart.field off.toNat 8 fits)
  unfold stored at slot ⊢
  rw [slot (by decide), slot (by decide), link, saved]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), canonical, rfl, rfl, rfl,
    nil.1, nil.2, rfl⟩

end BtcLean.Impl.ISA.X86.BuildWitness
