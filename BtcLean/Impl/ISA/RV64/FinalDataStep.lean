import BtcLean.Impl.ISA.RV64.FinalDataEntry

/-!
  # One step of btcd's finalOpcodeData on RV64

  Checked claims:
  * After a token, the function keeps its data slice and calls Next again.
  * After the last token, the function returns the slice that it kept.
-/

namespace BtcLean.Impl.ISA.RV64.FinalData

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m : Memory} {b ra ptr len cap : Word}

/-- Next has read a token. The function keeps its data slice and calls Next. -/
theorem again (mapped : Mapped btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData m)
    (ex : TextAccess p btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData.size)
    (write : Span p.writable b 376) (read : Span p.readable b 376) (aligned : b.toNat % 8 = 0)
    (stack : r 2 = b + 104) (yes : r 10 = 1)
    (first : readLE m (b + 280) 8 = ptr) (second : readLE m (b + 288) 8 = len)
    (third : readLE m (b + 296) 8 = cap) :
    CheckedArrives p ⟨btcdRV64FinalOpcodeDataBase + 340, r, m⟩ (fun t =>
      t.pc = btcdRV64NextBase ∧ t.regs 1 = btcdRV64FinalOpcodeDataBase + 340 ∧
      t.regs 2 = b + 104 ∧ t.regs 27 = r 27 ∧ t.regs 10 = b + 232 ∧
      t.mem = linked m b ptr len cap) := by
  have start : CheckedArrives p ⟨btcdRV64FinalOpcodeDataBase + 340, r, m⟩ (fun t =>
      t.pc = btcdRV64FinalOpcodeDataBase + 330 ∧ t.regs 2 = b + 104 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = b + 232 ∧ t.regs 7 = ptr ∧ t.regs 6 = len ∧ t.regs 5 = cap ∧ t.mem = m) := by
    rv_block mapped
    rw [yes, ite_eq_left (by decide)]
    rv_block mapped 330
    simp only [stack, BitVec.add_assoc, BitVec.reduceAdd]
    iterate 3
      refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
    exact ⟨_, .refl, rfl, stack, rfl, rfl, first, second, third, rfl⟩
  obtain ⟨⟨_, rs, _⟩, one, rfl, top, g, tok, t2, t1, t0, rfl⟩ := start
  dsimp only at top g tok t2 t1 t0
  obtain ⟨t, two, pc, rg, mem⟩ :=
    callNext mapped ex (textAway write ex.2) write aligned top
  refine ⟨t, one.trans two, pc, ?_⟩
  rw [rg, mem, t0, t1, t2]
  exact ⟨rfl, top, g, tok, rfl⟩

/-- Next has stopped without an error. The function returns the slice that it kept. -/
theorem finish (mapped : Mapped btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData m)
    (ex : TextAccess p btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData.size)
    (read : Span p.readable b 376) (aligned : b.toNat % 8 = 0)
    (stack : r 2 = b + 104) (no : r 10 = 0) (clean : readLE m (b + 304) 8 = 0)
    (link : readLE m (b + 104) 8 = ra)
    (first : readLE m (b + 320) 8 = ptr) (second : readLE m (b + 128) 8 = len)
    (third : readLE m (b + 136) 8 = cap) :
    CheckedArrives p ⟨btcdRV64FinalOpcodeDataBase + 340, r, m⟩ (fun t =>
      t.pc = ra &&& ~~~1 ∧ t.regs 2 = b + 352 ∧ t.regs 27 = r 27 ∧ t.regs 10 = ptr ∧
      t.regs 11 = len ∧ t.regs 12 = cap ∧ t.mem = m) := by
  rv_block mapped
  rw [no, ite_eq_right (by decide)]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [show readLE m (b + 304#64) 8 = 0 from clean, ite_eq_left (by decide)]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceAdd]
  iterate 4
    refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  exact ⟨congrArg (· &&& ~~~1) link, rfl, trivial, first, second, third, trivial⟩

end BtcLean.Impl.ISA.RV64.FinalData
