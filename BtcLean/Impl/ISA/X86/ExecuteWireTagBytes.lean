import BtcLean.Impl.ISA.X86.ExecuteWireTagPut

/-!
  # The x86-64 uint32 store

  Checked claims:
  * The linked little-endian method writes exactly the four low bytes of SI.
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

/-- The method writes the low 32 bits of SI to its actual buffer. -/
theorem wireTagBytes
    (mapped : Mapped btcdAMD64PutUint32Base btcdAMD64PutUint32 m)
    (ex : UserSpan p.executable btcdAMD64PutUint32Base btcdAMD64PutUint32.size)
    (write : UserSpan p.writable (r 3) 4) :
    CheckedArrives p ⟨btcdAMD64PutUint32Base + 20, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64PutUint32Base + 22 ∧ t.regs = r ∧ t.fsBase = fs ∧
      t.mem = storeLE 4 m (r 3) (r 6)) := by
  x86_block mapped
  simp only [zeroAdd, addZero]
  exact ⟨write, by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
