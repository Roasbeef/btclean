import BtcLean.Impl.ISA.X86.ExecuteDispatchPositive

/-!
  # The checked one-byte CHECKSIG result

  Checked claims:
  * The write targets the allocator result and precedes the engine read.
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

/-- The allocation receives one and becomes the sole byte of the
published slice. The actual engine slot survives the write. -/
theorem dispatchByte
    (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig m)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (recv : UserSpan p.readable (r 4 + 1096) 8)
    (gap : DisjointRead (r 0) 1 (r 4 + 1096) 8)
    (write : UserSpan p.writable (r 0) 1) :
    CheckedArrives p ⟨btcdAMD64OpcodeCheckSigBase + 2493, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64OpcodeCheckSigBase + 2512 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = 1 ∧ t.regs 1 = r 0 ∧ t.regs 9 = readLE m (r 4 + 1096) 8 ∧
      t.mem = storeLE 1 m (r 0) 1) := by
  x86_block mapped
  simp only [zeroAdd, addZero]
  refine ⟨write, ?_⟩
  have image := mapped.afterStore 1 1 (missesText write ex)
  x86_block image 2512
  simp only [zeroAdd]
  rw [gap.read_store]
  exact ⟨recv, by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
