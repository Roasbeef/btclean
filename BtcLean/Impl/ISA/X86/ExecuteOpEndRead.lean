import BtcLean.Impl.ISA.X86.ExecuteOpEndStart

/-!
  # The measured byte read in x86-64 scriptOpEnd

  Checked claims:
  * Each in-range cursor passes the unsigned check and loads its
    opcode. The twenty-byte push takes a distinct linked branch.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

variable {idx : Nat}

/-- Only the opcode byte is read, and the helper selects either
the direct push path or the ordinary one-byte successor. -/
theorem opEndRead (mapped : Mapped btcdAMD64ScriptOpEndBase btcdAMD64ScriptOpEnd m)
    (ex : UserSpan p.executable btcdAMD64ScriptOpEndBase btcdAMD64ScriptOpEnd.size)
    (opcode : UserSpan p.readable (0x9000 + word idx) 1)
    (program : r 0 = 0x9000) (len : r 3 = 25) (pos : r 7 = word idx)
    (tested : f = Flags.compare true 25 (word idx)) (bound : idx < 25)
    (seen : if idx = 2 then readLE m (0x9000 + word idx) 1 = 20 else
      78 < (readLE m (0x9000 + word idx) 1).toInt) :
    CheckedArrives p ⟨btcdAMD64ScriptOpEndBase + 18, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ScriptOpEndBase + (if idx = 2 then 42 else 278) ∧
      t.mem = m ∧ t.regs 4 = r 4 ∧ t.regs 14 = r 14 ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.fsBase = fs ∧
      t.regs 3 = 25 ∧ t.regs 2 = word idx + 1 ∧
      (idx = 2 → t.regs 1 = 20)) := by
  subst f
  x86_block mapped
  have small : (word idx).toNat < 25 := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact bound
  have diff : (25 : Word) ≠ word idx := ne_of_apply_ne BitVec.toNat small.ne'
  have bound' : ¬(25 : Word).toNat < (word idx).toNat := Nat.not_lt_of_ge small.le
  rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]; tauto)]
  x86_block mapped
  simp only [program, pos, zeroAdd]
  have add (x : Word) : x + 0 = x := BitVec.add_zero x
  simp only [add]
  refine ⟨opcode, ?_⟩
  by_cases push : idx = 2
  · rw [ite_eq_left push] at seen
    rw [seen, ite_eq_right (by decide)]
    simp only [ite_eq_left push]
    exact ⟨by dsimp only; decide, _, .refl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, len, rfl, fun _ => rfl⟩
  rw [ite_eq_right push] at seen
  change (78 : Word).toInt < _ at seen
  rw [ite_eq_left (decide_eq_true seen)]
  simp only [ite_eq_right push]
  exact ⟨by dsimp only; decide, _, .refl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, len, rfl, fun eq => (push eq).elim⟩

end BtcLean.Impl.ISA.X86.Execute
