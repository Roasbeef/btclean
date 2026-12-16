import BtcLean.Impl.ISA.X86.ExecuteSerializerReceive

/-!
  # Empty-channel fallback allocation

  Checked claims:
  * The checked AL test chooses the eight-byte slice request.
    Its actual nested call pushes the +159 continuation.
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

/-- The miss branch enters makeslice for a byte slice whose
length and capacity are both eight. Only the link word changes. -/
theorem serializerAllocate
    (mapped : Mapped btcdAMD64TxEncodeBase btcdAMD64TxEncode m)
    (ex : UserSpan p.executable btcdAMD64TxEncodeBase btcdAMD64TxEncode.size)
    (write : UserSpan p.writable (r 4 - 8) 8) (miss : r 0 = 0) :
    CheckedArrives p ⟨btcdAMD64TxEncodeBase + 120, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64MakeSliceBase ∧
      t.regs 4 = r 4 - 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = btcdAMD64ByteTypeBase ∧
      t.regs 3 = 8 ∧ t.regs 1 = 8 ∧
      t.mem = storeLE 8 m (r 4 - 8) (btcdAMD64TxEncodeBase + 159)) := by
  x86_block mapped
  rw [miss, ite_eq_left (by decide)]
  x86_block mapped
  exact ⟨write, by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
