import BtcLean.Impl.ISA.X86.ExecuteSigningCache

/-!
  # The first writer-cache comparison

  Checked claims:
  * A zero mask directs every type hash to entry zero.
  * Its empty type pointer differs from the linked digest pointer type.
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

/-- With a zero mask the first probe misses the actual type for
every received hash. The next block receives the empty slot. -/
theorem driverProbe
    (mapped : Mapped btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw m)
    (ex : UserSpan p.executable btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw.size)
    (read : UserSpan p.readable (btcdAMD64EmptyAssertCache + 8) 8)
    (empty : readLE m (btcdAMD64EmptyAssertCache + 8) 8 = 0)
    (cache : r 1 = btcdAMD64EmptyAssertCache) (mask : r 2 = 0) :
    CheckedArrives p ⟨btcdAMD64DoubleHashRawBase + 90, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64DoubleHashRawBase + 117 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 7 = 0 ∧ t.regs 8 = btcdAMD64ShaDigestPointerTypeBase ∧ t.mem = m) := by
  x86_block mapped
  simp only [cache, mask, zeroAdd]
  rw [show (r 3 &&& 0) <<< 4 = (0 : Word) by bv_decide, zeroAdd, empty]
  exact ⟨read, by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
