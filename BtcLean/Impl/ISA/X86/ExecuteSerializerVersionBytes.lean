import BtcLean.Impl.ISA.X86.ExecuteSerializerVersionSlice

/-!
  # The little-endian transaction version store

  Checked claims:
  * The body loads exactly four bytes from the transaction
    and stores their low word into the actual scratch area.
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

/-- The version is the first four bytes of the body header. -/
def versionWord (m : Memory) (tx : Word) : Word :=
  ((readLE m tx 4).truncate 32).zeroExtend 64

/-- The version store copies the four loaded bytes from AX to
the scratch pointer in R8, leaving the writer pair intact. -/
theorem serializerVersionBytes
    (mapped : Mapped btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody m)
    (ex : UserSpan p.executable btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody.size)
    (read : UserSpan p.readable (r 0) 4)
    (write : UserSpan p.writable (r 8) 4) :
    CheckedArrives p ⟨btcdAMD64TxEncodeBodyBase + 114, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64TxEncodeBodyBase + 119 ∧
      t.regs = put r 2 (versionWord m (r 0)) ∧ t.fsBase = fs ∧
      t.mem = storeLE 4 m (r 8) (versionWord m (r 0))) := by
  x86_block mapped
  simp only [zeroAdd, addZero]
  exact ⟨read, write, by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
