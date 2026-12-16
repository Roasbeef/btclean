import BtcLean.Impl.ISA.X86.ExecuteSigningProbe

/-!
  # The type-assertion miss path

  Checked claims:
  * An empty type slot causes the actual writer assertion call.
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

/-- After the failed comparison the nil entry terminates probing.
The driver then supplies the assertion and the actual concrete pointer
descriptor, with the linked +140 continuation on the stack. -/
theorem driverAssert
    (mapped : Mapped btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw m)
    (ex : UserSpan p.executable btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw.size)
    (write : UserSpan p.writable sp 8)
    (empty : r 7 = 0) (top : r 4 = sp + 8) :
    CheckedArrives p ⟨btcdAMD64DoubleHashRawBase + 117, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64TypeAssertBase ∧
      t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = btcdAMD64WriterAssertBase ∧ t.regs 3 = r 8 ∧
      t.mem = storeLE 8 m sp (btcdAMD64DoubleHashRawBase + 140)) := by
  x86_block mapped
  rw [empty, ite_eq_right (by decide)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, BitVec.add_zero]
  exact ⟨write, by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
