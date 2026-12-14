import BtcLean.Impl.ISA.X86.ExecuteConstructorStep

/-!
  # Three x86-64 verifier copies

  Checked claims:
  * All three instruction ranges perform the same fourteen-word
    transfer between disjoint records, using distinct address registers.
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

variable {src dst : Word}

/-- A verifier copy uses registers `a` and `b` for the two addresses
and retains all registers used by the constructor after the copy. -/
def CopySite (p : Permissions) (src dst : Word) (r : Nat → Word) (f : Flags)
    (m : Memory) (fs : Word) (a b : Nat) (start stop : Word) : Prop :=
  r a = src → r b = dst →
    CheckedArrives p ⟨btcdAMD64NewBaseSigVerifierBase + start, r, f, m, fs⟩ (fun u =>
      u.pc = btcdAMD64NewBaseSigVerifierBase + stop ∧ u.mem = copyFields m src dst 14 ∧
      u.regs 4 = r 4 ∧ u.regs 5 = r 5 ∧ u.regs 14 = r 14 ∧ u.fsBase = fs ∧
      u.regs 46 = r 46 ∧ u.regs 47 = r 47 ∧ u.regs 0 = r 0 ∧ u.regs 3 = r 3 ∧
      u.regs 2 = r 2 ∧ u.regs 11 = r 11)

/-- Each contiguous group of seven vector loads and stores copies
all fourteen fields to its own destination. -/
theorem copySites (code : Mapped btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier m)
    (ex : UserSpan p.executable btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier.size)
    (apart : DisjointRead dst 112 src 112)
    (read : UserSpan p.readable src 112) (write : UserSpan p.writable dst 112) :
    CopySite p src dst r f m fs 10 2 154 222 ∧
    CopySite p src dst r f m fs 2 11 230 298 ∧
    CopySite p src dst r f m fs 11 1 426 494 := by
  have safe := missesText write ex
  have img : Mapped btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier
      (copyFields m src dst 0) := code
  unfold CopySite
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro fromAddr toAddr
    iterate 7
      x86_block img
      simp only [zeroAdd, fromAddr, toAddr, BitVec.reduceAdd]
      apply copyStep img safe apart read write (by decide) (by decide) (by decide)
      intro img
    refine ⟨?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · dsimp only
      decide
    all_goals first | rfl | exact fromAddr | exact toAddr

end BtcLean.Impl.ISA.X86.Execute
