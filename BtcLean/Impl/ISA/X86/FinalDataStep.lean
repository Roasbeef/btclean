import BtcLean.Impl.ISA.X86.FinalDataAccess

/-!
  # One step of btcd's finalOpcodeData on x86-64

  Checked claims:
  * After a token, the function keeps its data slice and calls Next again.
  * After the last token, the function returns the slice that it kept.
-/

namespace BtcLean.Impl.ISA.X86.FinalData

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 16384

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {b bp ra fs ptr len cap : Word}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- When Next has a token, the function loads its data slice and calls Next. -/
theorem again (mapped : Mapped btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData m)
    (ex : UserSpan p.executable btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData.size)
    (write : UserSpan p.writable b 320) (read : UserSpan p.readable b 320)
    (stack : r 4 = b + 48) (yes : r 0 = 1) (at₁ : readLE m (b + 216) 8 = ptr)
    (at₂ : readLE m (b + 224) 8 = len) (at₃ : readLE m (b + 232) 8 = cap) :
    CheckedArrives p ⟨btcdAMD64FinalOpcodeDataBase + 402, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NextBase ∧ t.regs 4 = b + 40 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = b + 168 ∧
      t.mem = linked m b ptr len cap) := by
  have first : CheckedArrives p ⟨btcdAMD64FinalOpcodeDataBase + 402, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64FinalOpcodeDataBase + 379 ∧ t.regs 4 = b + 48 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = b + 168 ∧ t.regs 1 = cap ∧ t.regs 2 = len ∧ t.regs 3 = ptr ∧ t.mem = m) := by
    x86_block mapped
    rw [yes, ite_eq_left (by decide)]
    x86_block mapped 379
    simp only [stack, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
    refine ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
      Spend.xSlot read (by decide), ?_, _, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl, at₃,
      at₂, at₁, rfl⟩
    dsimp only
    decide
  obtain ⟨user, ⟨_, regs, f', _, tls⟩, one, rfl, top, base, g, seg, lo, hi, tok, cx, dx, bx, rfl⟩ :=
    first
  dsimp only at top base g seg lo hi tok cx dx bx
  subst tls
  obtain ⟨_, t, two, pc, rg, seg, mem⟩ :=
    callNext (f := f') (fs := fs) mapped ex (textAway write ex) write top
  refine ⟨user, t, one.trans two, pc, ?_⟩
  rw [rg, mem, cx, dx, bx]
  exact ⟨rfl, base, g, seg, lo, hi, tok, rfl⟩

/-- When Next has no more tokens and no error, the function returns the slice that
it kept. -/
theorem finish (mapped : Mapped btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData m)
    (ex : UserSpan p.executable btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData.size)
    (read : UserSpan p.readable b 320) (stack : r 4 = b + 48) (done : r 0 = 0)
    (clear : readLE m (b + 240#64) 8 = 0) (saved : readLE m (b + 288) 8 = bp)
    (link : readLE m (b + 296) 8 = ra) (canonical : ra.toNat < 2 ^ 47)
    (at₁ : readLE m (b + 256) 8 = ptr) (at₂ : readLE m (b + 64) 8 = len)
    (at₃ : readLE m (b + 72) 8 = cap) :
    RunToRet (some p) ⟨btcdAMD64FinalOpcodeDataBase + 402, r, f, m, fs⟩ (fun t =>
      t.pc = ra ∧ t.regs 4 = b + 304 ∧ t.regs 5 = bp ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = ptr ∧ t.regs 3 = len ∧ t.regs 1 = cap ∧
      t.mem = m) := by
  have exec : Need (some p) (fun p => UserSpan p.executable btcdAMD64FinalOpcodeDataBase
      btcdAMD64FinalOpcodeData.size) := Need.some.mpr ex
  x86_block mapped
  rw [done, ite_eq_right (by decide)]
  x86_block mapped
  simp only [stack, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [clear, ite_eq_left (by decide)]
  x86_block mapped
  simp only [stack, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  iterate 5 refine ⟨Spend.xSlot read (by decide), ?_⟩
  have target : (readLE m (b + 296) 8).toNat < 2 ^ 47 := by rwa [link]
  exact ⟨target, link, rfl, saved, at₁, at₂, at₃⟩

end BtcLean.Impl.ISA.X86.FinalData
