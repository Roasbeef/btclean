import BtcLean.Impl.ISA.X86.Chain.WitnessProgram.Copy

/-!
# Core's witness program test on x86-64

`CScript::IsWitnessProgram` recognizes the outputs of segregated witness. Core
calls it for the script of the spent output and for the redeem script.

Checked claims:

* `leads_isWitnessProgram`: the machine code returns the version and the
  program of the Lean rule `witnessProgram?`, or false.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (program_rest)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs s : Word} {r : Nat → Word}
  {f : Flags} {bytes : List UInt8} {m : Memory}

/-- `CScript::IsWitnessProgram` recognizes the witness programs and returns
their version and their bytes. -/
theorem leads_isWitnessProgram (host : Host p lib fs) (code : Linked p CoreConnectAMD64.image m)
    (cover : lib.Covers (heapLibrary (native H))) (site : ProgramSite p H r bytes s m) :
    Leads p lib ⟨coreAMD64IsWitnessProgramBase, r, f, m, fs⟩ (ProgramBack p H r f fs bytes m) := by
  refine (programTest host code site).bind ?_
  rintro t (done | ⟨v, program, found, now⟩)
  · exact .done done
  obtain ⟨low, high, small, _⟩ := program_rest found
  exact from_there (programRange site small ⟨low, high⟩ now host) fun _ _ _ now =>
    programCopy host cover site found now

end BtcLean.Impl.ISA.X86.Chain
