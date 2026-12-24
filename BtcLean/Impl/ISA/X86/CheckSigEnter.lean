import BtcLean.Impl.ISA.X86.CheckSigFrame

/-!
  # The prologue of x86-64 EvalChecksig

  The helper saves the caller's registers, loads its four stack
  arguments and stores the stack guard. The two ECDSA versions share
  the path at +352.

  Checked claims:
  * Versions zero and one reach +352 with every argument in place.
  * The prologue writes only the helper's frame.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp fs version checker err out : Word}

/-- The frame after the prologue. -/
def entered (m : Memory) (sp fs : Word) (r : Nat → Word) : Memory :=
  let a := storeLE 8 (storeLE 8 (storeLE 8 m (sp + 176#64) (r 15)) (sp + 168#64) (r 14))
    (sp + 160#64) (r 13)
  let b := storeLE 8 (storeLE 8 (storeLE 8 a (sp + 152#64) (r 12)) (sp + 144#64) (r 5))
    (sp + 136#64) (r 3)
  storeLE 8 (storeLE 8 b sp (readLE m (sp + 192#64) 8)) (sp + 120#64) (readLE m (fs + 40#64) 8)

/-- The prologue changes only the helper's stack. -/
theorem entered_changes (m : Memory) (sp fs : Word) (r : Nat → Word) :
    Changes [stackRange sp] m (entered m sp fs r) := by
  have own : (sp - BitVec.ofNat 64 65536, 65720) ∈ [stackRange sp] := List.mem_singleton.mpr rfl
  simp only [entered]
  stack_changes own

/-- The first instructions save six registers and select the path of the
two ECDSA versions. -/
theorem enter (code : Linked p m) (room : Room p sp) (top : r 4 = sp + 184#64)
    (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 65536) 65720 (fs + 40#64) 8)
    (kind : readLE m (sp + 200#64) 4 = version) (ecdsa : version = 0 ∨ version = 1)
    (errArg : readLE m (sp + 208#64) 8 = err) (outArg : readLE m (sp + 216#64) 8 = out) :
    CheckedArrives p ⟨here + 0, r, f, m, fs⟩ (fun t =>
      t.pc = here + 352 ∧ t.fsBase = fs ∧ t.mem = entered m sp fs r ∧ t.regs 4 = sp ∧
      t.regs 2 = r 2 ∧ t.regs 1 = r 1 ∧ ∀ j ∈ calleeSaved, t.regs j =
        live version (r 7) (r 6) (((r 9).truncate 32).zeroExtend 64) err out j) := by
  have ex := (code .helper).2
  replace code := (code .helper).1
  simp only [Code.base, Code.image] at code ex
  x86_walk code ex room [top, kind, errArg, outArg, StackReads.foreign away,
    StackReads.foreignTop away]
  rcases ecdsa with rfl | rfl
  all_goals
    simp (config := { decide := true }) only [↓reduceIte]
    x86_block code
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl,
      calleeSaved_all.mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end BtcLean.Impl.ISA.X86.CheckSig
