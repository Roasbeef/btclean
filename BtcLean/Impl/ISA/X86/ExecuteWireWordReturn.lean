import BtcLean.Impl.ISA.X86.ExecuteWireWordCall

/-!
  # The two x86-64 input word epilogues

  Checked claims:
  * Both measured continuations relay the interface error and restore their actual caller frames.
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

/-- The outpoint and input epilogues use different frame sizes.
Both load BP and the return address from their own protected slots. -/
theorem wireWordReturn (seq : Bool) (link : Word)
    (mapped : Mapped (wireWordBase seq) (wireWordImage seq) m)
    (ex : UserSpan p.executable (wireWordBase seq) (wireWordImage seq).size)
    (read : UserSpan p.readable sp (if seq then 88 else 48)) (top : r 4 = sp)
    (ret : readLE m (sp + if seq then 80 else 40) 8 = link)
    (canonical : link.toNat < 2 ^ 47) :
    RunToRet (some p) ⟨wireWordLink seq, r, f, m, fs⟩
      (fun t => t.pc = link ∧ t.regs 4 = sp + (if seq then 88 else 48) ∧
        t.regs 5 = readLE m (sp + if seq then 72 else 32) 8 ∧
        t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
        t.mem = m ∧ t.regs 0 = r 3 ∧ t.regs 3 = r 1) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable (wireWordBase seq) (wireWordImage seq).size) :=
    Need.some.mpr ex
  cases seq <;>
    simp only [wireWordLink, wireWordBase, wireWordImage, Bool.false_eq_true, ↓reduceIte] at *
  all_goals
    x86_block mapped
    simp only [top, BitVec.reduceAdd]
    exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
      by erw [ret]; exact canonical, ret, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
