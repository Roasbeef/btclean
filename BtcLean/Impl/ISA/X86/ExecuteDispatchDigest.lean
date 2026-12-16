import BtcLean.Impl.ISA.X86.ExecuteDispatchCache

/-!
  # The digest in the signature check

  Checked claims:
  * The digest retains its actual pointer, length and
    capacity when copied into the verifier packet.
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

/-- All three digest words are taken from the live registers
and stored after the key and the two signature headers. -/
theorem dispatchDigest
    (mapped : Mapped btcdAMD64BaseSigVerifierVerifyBase btcdAMD64BaseSigVerifierVerify m)
    (ex : UserSpan p.executable btcdAMD64BaseSigVerifierVerifyBase
      btcdAMD64BaseSigVerifierVerify.size)
    (write : UserSpan p.writable sp 152)
    (top : r 4 = sp) :
    CheckedArrives p ⟨btcdAMD64BaseSigVerifierVerifyBase + 230, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64BaseSigVerifierVerifyBase + 254 ∧ t.fsBase = fs ∧
      t.mem = dispatchSlice m sp 128 (r 0) (r 3) (r 1) ∧ t.regs = r) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m1 := mapped.afterStore 8 (r 3) (safe.storeField 136 8 (by decide))
  x86_block m1
  simp only [zeroAdd, top]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m2 := m1.afterStore 8 (r 1) (safe.storeField 144 8 (by decide))
  x86_block m2
  simp only [zeroAdd, top]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
