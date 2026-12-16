import BtcLean.Impl.ISA.X86.ExecuteDispatchDigest

/-!
  # The linked call to the signature checker

  Checked claims:
  * The verifier passes the active packet with the signature
    cache loaded from the actual engine.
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

/-- The verifier reads the engine pointer and then the cache word.
The linked call publishes the packet and the +269 return address. -/
theorem dispatchCheck
    (mapped : Mapped btcdAMD64BaseSigVerifierVerifyBase btcdAMD64BaseSigVerifierVerify m)
    (ex : UserSpan p.executable btcdAMD64BaseSigVerifierVerifyBase
      btcdAMD64BaseSigVerifierVerify.size)
    (read : UserSpan p.readable ptr 8)
    (engine : UserSpan p.readable (vm + 88) 8) (write : UserSpan p.writable sp 8)
    (arg : r 9 = ptr) (addr : readLE m ptr 8 = vm)
    (top : r 4 = sp + 8) :
    CheckedArrives p ⟨btcdAMD64BaseSigVerifierVerifyBase + 254, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CheckSignatureBase ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m sp (btcdAMD64BaseSigVerifierVerifyBase + 269) ∧
      t.regs 0 = readLE m (vm + 88) 8 ∧ t.regs 3 = r 2 ∧
      t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47) := by
  have add (x : Word) : x + 0 = x := BitVec.add_zero _
  x86_block mapped
  simp only [zeroAdd, top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, add, BitVec.add_zero, arg, addr]
  exact ⟨read, engine, write, by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
