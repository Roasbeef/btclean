import BtcLean.Impl.ISA.X86.ExecuteSigningResetExit

/-!
  # The hash driver's first interface lookup

  Checked claims:
  * The original assertion supplies the cache and the linked
    hash table supplies the concrete type hash.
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

/-- The driver obtains the cache and mask from the assertion and
the type hash from its actual hash interface. -/
theorem driverCache
    (mapped : Mapped btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw m)
    (ex : UserSpan p.executable btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw.size)
    (descriptor : UserSpan p.readable btcdAMD64WriterAssertBase 8)
    (read : UserSpan p.readable btcdAMD64EmptyAssertCache 8)
    (typ : UserSpan p.readable (btcdAMD64HashITabBase + 16) 4)
    (cache : readLE m btcdAMD64WriterAssertBase 8 = btcdAMD64EmptyAssertCache)
    (mask : readLE m btcdAMD64EmptyAssertCache 8 = 0) :
    CheckedArrives p ⟨btcdAMD64DoubleHashRawBase + 69, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64DoubleHashRawBase + 90 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 1 = btcdAMD64EmptyAssertCache ∧ t.regs 2 = 0 ∧
      t.regs 3 = ((readLE m (btcdAMD64HashITabBase + 16) 4).truncate 32).zeroExtend 64 ∧
      t.mem = m) := by
  x86_block mapped
  simp only [zeroAdd, addZero]
  erw [cache, mask]
  exact ⟨descriptor, read, typ, by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
