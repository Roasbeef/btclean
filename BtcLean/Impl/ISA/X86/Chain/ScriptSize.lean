import BtcLean.Impl.ISA.RV64.Chain.Objects
import BtcLean.Impl.ISA.X86.Wide.Tactic

/-!
  # The size field of a script on x86-64

  The size field of a script object has 32 bits. It counts 29 more than the
  contents if the contents lie in a block. The code loads it with a zero
  extension and does the arithmetic in 32 bits.

  Checked claims:
  * `size_field`: the field gives the size in both forms of storage.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (ScriptAt)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Symbolic

variable {p : Permissions} {a : Word} {m : Memory} {bytes : List UInt8}

/-- The field gives the size. The code subtracts 29 if the bytes are not inline. -/
theorem size_field (h : ScriptAt p a bytes m) : ∃ v : BitVec 32,
    readLE m (a + 28#64) 4 = v.setWidth 64 ∧
      (v = BitVec.ofNat 32 bytes.length ∧ bytes.length ≤ 28 ∨ 28 < v.toNat ∧
        (v.setWidth 64 + 18446744073709551587#64).setWidth 32 = BitVec.ofNat 32 bytes.length) := by
  obtain ⟨_, small, data, stored, _⟩ := h
  rcases stored with ⟨size, short, _⟩ | ⟨size, _⟩
  · refine ⟨BitVec.ofNat 32 bytes.length, ?_, .inl ⟨rfl, short⟩⟩
    rw [wide_small (by omega)]
    exact size
  · refine ⟨BitVec.ofNat 32 (bytes.length + 29), ?_, .inr ⟨?_, ?_⟩⟩
    · rw [wide_small (by omega)]
      exact size
    · rw [toNat_small32 (by omega)]
      omega
    · rw [wide_small (by omega), BitVec.ofNat_add, BitVec.add_assoc,
        show BitVec.ofNat 64 29 + 18446744073709551587#64 = 0#64 by decide, BitVec.add_zero,
        narrow_ofNat]

end BtcLean.Impl.ISA.X86.Chain
