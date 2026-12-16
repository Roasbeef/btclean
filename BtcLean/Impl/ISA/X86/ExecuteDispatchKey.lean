import BtcLean.Impl.ISA.X86.ExecuteDispatchTail

/-!
  # The public key in the linked check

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

/-- The check packet receives the length and capacity first, then
the pointer into the original read-only argument bytes. -/
def dispatchSlice (m : Memory) (sp : Word) (off : Nat) (src len cap : Word) : Memory :=
  let a := storeLE 8 m (sp + word (off + 8)) len
  let b := storeLE 8 a (sp + word (off + 16)) cap
  storeLE 8 b (sp + word off) src

/-- These live registers suffice to continue the check after each copy. -/
def DispatchRegs (r q : Nat → Word) (ptr : Word) : Prop :=
  q 9 = ptr ∧ q 4 = r 4 ∧ q 5 = r 5 ∧ q 14 = r 14 ∧ q 46 = r 46 ∧ q 47 = r 47 ∧
  q 2 = r 2 ∧ q 0 = r 0 ∧ q 3 = r 3 ∧ q 1 = r 1

/-- The loaded public key slice is stored in the active check
without changing the other live arguments. -/
theorem dispatchKey
    (mapped : Mapped btcdAMD64BaseSigVerifierVerifyBase btcdAMD64BaseSigVerifierVerify m)
    (ex : UserSpan p.executable btcdAMD64BaseSigVerifierVerifyBase
      btcdAMD64BaseSigVerifierVerify.size)
    (read : UserSpan p.readable sp 176) (arg : readLE m (sp + 168) 8 = ptr)
    (receiver : UserSpan p.readable ptr 80) (write : UserSpan p.writable sp 152)
    (top : r 4 = sp) :
    CheckedArrives p ⟨btcdAMD64BaseSigVerifierVerifyBase + 141, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64BaseSigVerifierVerifyBase + 176 ∧ t.fsBase = fs ∧
      t.mem = dispatchSlice m sp 56 (readLE m (ptr + 56) 8)
        (readLE m (ptr + 64) 8) (readLE m (ptr + 72) 8) ∧
      DispatchRegs r t.regs ptr) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top, arg]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot receiver (by decide),
    Spend.xSlot receiver (by decide), Spend.xSlot receiver (by decide),
    Spend.xSlot write (by decide), ?_⟩
  have m1 := mapped.afterStore 8 (readLE m (ptr + 64) 8) (safe.storeField 64 8 (by decide))
  x86_block m1
  simp only [zeroAdd, top]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m2 := m1.afterStore 8 (readLE m (ptr + 72) 8) (safe.storeField 72 8 (by decide))
  x86_block m2
  simp only [zeroAdd, top]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, rfl, rfl,
    by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
