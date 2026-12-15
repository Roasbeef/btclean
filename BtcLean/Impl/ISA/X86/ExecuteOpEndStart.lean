import BtcLean.Impl.ISA.X86.ExecuteFindStart

/-!
  # The x86-64 scriptOpEnd frame

  Checked claims:
  * The linked helper saves BP and the program pointer, then tests
    the supplied cursor against the actual script length.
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

variable {s t u v : State}

variable {idx : Nat}

/-- Only the saved caller BP and program pointer are written. -/
def opEndSaved (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  storeLE 8 (storeLE 8 m sp (r 5)) (sp + 16) (r 0)

/-- The last possible cursor selects exhaustion. Earlier cursors
proceed to the second, unsigned bounds check. -/
theorem opEndStart (mapped : Mapped btcdAMD64ScriptOpEndBase btcdAMD64ScriptOpEnd m)
    (ex : UserSpan p.executable btcdAMD64ScriptOpEndBase btcdAMD64ScriptOpEnd.size)
    (write : UserSpan p.writable sp 24) (top : r 4 = sp + 8)
    (len : r 3 = 25) (pos : r 7 = word idx) (bound : idx ≤ 25) :
    CheckedArrives p ⟨btcdAMD64ScriptOpEndBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ScriptOpEndBase + (if idx = 25 then 283 else 18) ∧
      t.flags = Flags.compare true 25 (word idx) ∧
      t.mem = opEndSaved m sp r ∧ t.regs 4 = sp ∧ t.regs 14 = r 14 ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.fsBase = fs ∧
      t.regs 0 = r 0 ∧ t.regs 3 = 25 ∧ t.regs 7 = word idx) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, BitVec.add_sub_cancel]
  refine ⟨by simpa using write.field 0 8 (by decide), ?_⟩
  have low : DisjointRead sp 8 btcdAMD64ScriptOpEndBase btcdAMD64ScriptOpEnd.size := by
    simpa using safe.storeField 0 8 (by decide)
  have saved := mapped.afterStore 8 (r 5) low
  x86_block saved
  have add (x : Word) : 0 + x = x := BitVec.zero_add x
  simp only [add]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have code := saved.afterStore 8 (r 0) (safe.storeField 16 8 (by decide))
  x86_block code
  simp only [len, pos]
  have cases : (decide ((25 : Word).toInt ≤ (word idx).toInt) = true) ↔ idx = 25 := by
    rw [decide_eq_true_eq, word_signed (by omega)]
    change 25 ≤ (idx : Int) ↔ idx = 25
    omega
  rw [if_congr cases rfl rfl]
  by_cases eq : idx = 25
  · rw [ite_eq_left eq]
    simp only [ite_eq_left eq]
    exact ⟨by dsimp only; decide, _, .refl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, len, pos⟩
  rw [ite_eq_right eq]
  simp only [ite_eq_right eq]
  exact ⟨by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, len, pos⟩

end BtcLean.Impl.ISA.X86.Execute
