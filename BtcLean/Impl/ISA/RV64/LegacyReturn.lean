import BtcLean.Impl.ISA.RV64.LegacyEnv

/-!
  # The two returns of RV64 calcSignatureHash

  Checked claims:
  * Both returns go to the link that the prologue saved, for any caller.
  * They return a slice of length and capacity 32 at the allocated buffer.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp back : Word}

/-- The SIGHASH_SINGLE case sets the first byte of the cleared buffer. -/
theorem singleReturn
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (safe : DisjointRead (r 10) 1 btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (write : DataAccess p.writable (r 10) 1) (read : DataAccess p.readable (r 2) 8)
    (gap : DisjointRead (r 10) 1 (r 2) 8)
    (saved : readLE m (r 2) 8 = back) (even : back &&& ~~~1 = back) :
    RunToRet (some p) ⟨btcdRV64CalcSignatureHashBase + 96, r, m⟩ (fun t =>
      t.pc = back ∧ t.mem = storeLE 1 m (r 10) 1 ∧
      t.regs 2 = r 2 + 240 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧
      t.regs 11 = 32 ∧ t.regs 12 = 32) := by
  have access : Need (some p) (fun p => TextAccess p btcdRV64CalcSignatureHashBase
      btcdRV64CalcSignatureHash.size) := Need.some.mpr ex
  rv_block mapped
  refine ⟨write, ?_⟩
  have next := mapped.afterStore 1 1 safe
  rv_block next
  rw [DisjointRead.read_store gap, saved]
  exact ⟨read, even, trivial⟩

/-- The ordinary case reloads the pointer of the buffer. -/
theorem digestReturn
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (result : DataAccess p.readable (r 2 + 232) 8) (read : DataAccess p.readable (r 2) 8)
    (saved : readLE m (r 2) 8 = back) (even : back &&& ~~~1 = back) :
    RunToRet (some p) ⟨btcdRV64CalcSignatureHashBase + 584, r, m⟩ (fun t =>
      t.pc = back ∧ t.mem = m ∧
      t.regs 2 = r 2 + 240 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = readLE m (r 2 + 232) 8 ∧ t.regs 11 = 32 ∧ t.regs 12 = 32) := by
  have access : Need (some p) (fun p => TextAccess p btcdRV64CalcSignatureHashBase
      btcdRV64CalcSignatureHash.size) := Need.some.mpr ex
  rv_block mapped
  rw [saved]
  exact ⟨result, read, even, trivial⟩

end BtcLean.Impl.ISA.RV64.Legacy
