import BtcLean.Impl.ISA.X86.EngineParse
import BtcLean.Impl.ISA.X86.EnginePushReject

/-!
  # The error for a long script in the x86-64 constructor

  NewEngine accepts scripts of up to 10,000 bytes. For a longer script it builds an error in its
  frame and calls convT to copy it.

  Checked claims:
  * With the header of a longer script, the loop reaches convT with error number 13.
  * NewEngine then returns no engine and the copy of the error.
  * It keeps the live bytes of its caller.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (errorType word word_signed)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {respond : State → Option State} {m : Memory}
  {r : Nat → Word} {f : Flags} {sp fs bp ra cursor script cap : Word} {i n : Nat} {s : State}

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w

/-- For a script with more than 10,000 bytes the loop calls convT with the error. -/
theorem requestLong (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (safe : DisjointRead sp 296 btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (write : UserSpan p.writable sp 296) (read : UserSpan p.readable cursor 24)
    (slice : SliceAt m cursor script (word n) cap) (stack : r 4 = sp + 8) (ptr : r 0 = cursor)
    (index : r 3 = word i) (range : i < 2) (long : 10000 < n) (fits : n < 2 ^ 63) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 1159, r, f, m, fs⟩ (fun s =>
      s.pc = btcdAMD64ConvTBase ∧ s.regs 4 = sp ∧ s.regs 5 = r 5 ∧
      s.regs 14 = r 14 ∧ s.fsBase = fs ∧ s.regs 46 = r 46 ∧ s.regs 47 = r 47 ∧
      s.regs 0 = errorType btcdAMD64ErrorITab ∧ s.regs 3 = sp + 128 ∧
      Framed m s.mem sp 296 ∧ readLE s.mem sp 8 = btcdAMD64NewEngineBase + 1295 ∧
      readLE s.mem (sp + 192) 8 = readLE m (sp + 192) 8 ∧
      readLE s.mem (sp + 200) 8 = readLE m (sp + 200) 8 ∧
      Spend.ErrorAt s.mem (sp + 128) 13 0xada2fb 49) := by
  have initial : Framed m m sp 296 := fun _ _ _ => rfl
  x86_block mapped
  rw [index, ite_eq_right (by interval_cases i <;> decide)]
  x86_block mapped
  simp only [ptr, zeroAdd]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [slice.2.1, word_signed fits, ite_eq_left (by
    refine decide_eq_true ?_
    change (10000 : Int) < (n : Int)
    omega)]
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

/-- After the answer of convT, NewEngine returns the copy and no engine. -/
theorem leaveLong (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (read : UserSpan p.readable sp 296) (stack : r 4 = sp + 8)
    (saved : readLE m (sp + 192) 8 = bp)
    (address : readLE m (sp + 200) 8 = ra) (canonical : ra.toNat < 2 ^ 47) :
    RunToRet (some p) ⟨btcdAMD64NewEngineBase + 1295, r, f, m, fs⟩ (fun t =>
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
