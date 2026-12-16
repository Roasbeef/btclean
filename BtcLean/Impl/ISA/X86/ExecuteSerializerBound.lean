import BtcLean.Impl.ISA.X86.ExecuteSerializerAllocate

/-!
  # The fallback slice bound

  Checked claims:
  * The allocator continuation preserves the buffer address
    and passes the unsigned length check before the first store.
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

/-- The linked allocation continuation sets the capacity and
branches to the header stores with the returned address in DX. -/
theorem serializerBound
    (mapped : Mapped btcdAMD64TxEncodeBase btcdAMD64TxEncode m)
    (ex : UserSpan p.executable btcdAMD64TxEncodeBase btcdAMD64TxEncode.size) :
    CheckedArrives p ⟨btcdAMD64TxEncodeBase + 159, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64TxEncodeBase + 178 ∧ t.regs = put (put r 11 8) 2 (r 0) ∧
      t.mem = m ∧ t.fsBase = fs) := by
  x86_block mapped
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
