import BtcLean.Impl.ISA.X86.ExecuteWireAmountStart

/-!
  # The x86-64 output argument saves

  Checked claims:
  * The implicit row read and actual scratch length guard lead to seven argument stores.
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

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

/-- The full set of live output arguments is saved after the two checks. -/
def amountSpills (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 4 m (sp + 104) (r 1)
  let m := storeLE 8 m (sp + 112) (r 6)
  let m := storeLE 8 m (sp + 96) (r 3)
  let m := storeLE 8 m (sp + 88) (r 0)
  let m := storeLE 8 m (sp + 136) (r 10)
  let m := storeLE 8 m (sp + 128) (r 9)
  let m := storeLE 8 m (sp + 120) (r 8)
  m

/-- Every spill lies in the 144-byte frame and incoming argument area. -/
theorem amountSpills_frame (m : Memory) (sp : Word) (r : Nat → Word) :
    Framed m (amountSpills m sp r) sp 144 := by
  unfold amountSpills
  iterate 7 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The actual first byte is readable and the measured length is eight.
The checked stores preserve all the live registers for the amount read. -/
theorem wireAmountSave
    (mapped : Mapped btcdAMD64WriteTxOutBufBase btcdAMD64WriteTxOutBuf m)
    (ex : UserSpan p.executable btcdAMD64WriteTxOutBufBase btcdAMD64WriteTxOutBuf.size)
    (read : UserSpan p.readable (r 6) 1) (write : UserSpan p.writable (r 4) 144)
    (size : r 9 = 8) :
    CheckedArrives p ⟨btcdAMD64WriteTxOutBufBase + 33, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64WriteTxOutBufBase + 85 ∧ t.regs = r ∧ t.fsBase = fs ∧
      t.mem = amountSpills m (r 4) r) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, addZero]
  refine ⟨read, ?_⟩
  rw [size, ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 4 (r 1) (safe.storeField 104 4 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 6) (safe.storeField 112 8 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 3) (safe.storeField 96 8 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 0) (safe.storeField 88 8 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 10) (safe.storeField 136 8 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 9) (safe.storeField 128 8 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
