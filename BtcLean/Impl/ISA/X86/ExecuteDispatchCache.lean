import BtcLean.Impl.ISA.X86.ExecuteDispatchDER

/-!
  # The cache signature in the linked check

  Checked claims:
  * The three source fields retain their measured values
    through the ordered slice stores.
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

/-- The loaded cache signature slice is stored in the active check
without changing the other live arguments. -/
theorem dispatchCache
    (mapped : Mapped btcdAMD64BaseSigVerifierVerifyBase btcdAMD64BaseSigVerifierVerify m)
    (ex : UserSpan p.executable btcdAMD64BaseSigVerifierVerifyBase
      btcdAMD64BaseSigVerifierVerify.size)
    (arg : r 9 = ptr)
    (receiver : UserSpan p.readable ptr 80) (write : UserSpan p.writable sp 152)
    (top : r 4 = sp) :
    CheckedArrives p ⟨btcdAMD64BaseSigVerifierVerifyBase + 203, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64BaseSigVerifierVerifyBase + 230 ∧ t.fsBase = fs ∧
      t.mem = dispatchSlice m sp 104 (readLE m (ptr + 32) 8)
        (readLE m (ptr + 40) 8) (readLE m (ptr + 48) 8) ∧
      DispatchRegs r t.regs ptr) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top, arg]
  refine ⟨Spend.xSlot receiver (by decide),
    Spend.xSlot receiver (by decide), Spend.xSlot receiver (by decide),
    Spend.xSlot write (by decide), ?_⟩
  have m1 := mapped.afterStore 8 (readLE m (ptr + 40) 8) (safe.storeField 112 8 (by decide))
  x86_block m1
  simp only [zeroAdd, top]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m2 := m1.afterStore 8 (readLE m (ptr + 48) 8) (safe.storeField 120 8 (by decide))
  x86_block m2
  simp only [zeroAdd, top]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, rfl, rfl,
    arg, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
