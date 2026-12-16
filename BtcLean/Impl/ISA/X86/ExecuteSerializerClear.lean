import BtcLean.Impl.ISA.X86.ExecuteSerializerSave

/-!
  # Encoder locals before the receive

  Checked claims:
  * The deferred-call flag and two words are cleared before
    loading the pool handle.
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

/-- The first three stores clear one flag and one vector. -/
def serializerLocals (m : Memory) (sp : Word) : Memory :=
  clearPair (storeLE 1 m (sp + 63) 0) sp 64

/-- The checked byte and vector stores preserve all registers and
leave execution at the instruction that loads the global channel. -/
theorem serializerClear
    (mapped : Mapped btcdAMD64TxEncodeBase btcdAMD64TxEncode m)
    (ex : UserSpan p.executable btcdAMD64TxEncodeBase btcdAMD64TxEncode.size)
    (write : UserSpan p.writable sp 200)
    (top : r 4 = sp) (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64TxEncodeBase + 74, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64TxEncodeBase + 85 ∧ t.regs = r ∧ t.fsBase = fs ∧
      t.mem = serializerLocals m sp) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have cleared := mapped.afterStore 1 0 (safe.storeField 63 1 (by decide))
  x86_block cleared
  simp only [top, zeroAdd, lo, hi]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
