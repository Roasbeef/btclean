import BtcLean.Impl.ISA.EvalImages
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.RV64.Tactic
import BtcLean.Impl.ISA.X86.Tactic

/-!
  # Core's empty stack rejection on two machines

  Start VerifyScript with initialized local statics, two empty scripts,
  an optional error output and distinct saved register values. Both EvalScript
  calls execute their linked bodies. The only synthetic result is the
  resolved RV64 memset function. Check the linked stub, arguments and fill order.
-/

namespace CoreSpendCheck

open BtcLean.Impl.ISA BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.Btcd.RiscV (Word Memory State storeLE store64 readLE step)

private def initial (verify eval : Array (BitVec 8)) (base entry : Word)
    (guards : List Word) (sigIndirect pkIndirect : Bool) : Memory :=
  let m : Memory := fun p =>
    if h : (p - base).toNat < verify.size then verify[(p - base).toNat]
    else if h : (p - entry).toNat < eval.size then eval[(p - entry).toNat]
    else if guards.contains p then 1
    else if (p - 0x7000).toNat < 4096 then 0x5a
    else 0
  let m := if sigIndirect then storeLE 4 (store64 m 0x2000 0x2400) 0x201c 29 else m
  let m := if pkIndirect then storeLE 4 (store64 m 0x3000 0x3400) 0x301c 29 else m
  let m := store64 (store64 m 0xd04a98 0x6028) 0x6028 0xc0ffee
  store64 (store64 m 0x4000 0xffffffff) 0x8008 0x5000

private def runRV (s : State) (calls : Nat) (fills : List Word) :
    Nat → Except String (State × Nat)
  | 0 => .error "fuel"
  | fuel + 1 => do
    let r := s.regs
    if s.pc == 0x5200 then
      unless r 28 == 0x5200 && r 6 == coreRV64MemsetPLTBase + 12 do
        throw "Unexpected memset stub state."
      let dest :: rest := fills | throw "Unexpected additional memset call."
      unless r 10 == dest && r 11 == 0 && r 12 == 32 do throw "Unexpected memset arguments."
      let out : Memory := fun p => if (p - r 10).toNat < 32 then 0 else s.mem p
      return ← runRV ⟨r 1, r, out⟩ calls rest fuel
    let some t := step s | throw s!"RV64 unsupported {s.pc} after {calls} calls"
    if t.pc == 0x5000 then
      unless fills.isEmpty do throw "Missing memset call."
      unless readLE s.mem s.pc 2 == 0x8082 do throw "unexpected RV64 return"
      return (t, calls)
    runRV t (if t.pc == coreRV64EvalScriptBase then calls + 1 else calls) fills fuel

private def runX (s : X86.State) (calls : Nat) : Nat → Except String (X86.State × Nat)
  | 0 => .error "fuel"
  | fuel + 1 => do
    let some t := X86.step s | throw s!"x86-64 unsupported {s.pc} after {calls} calls"
    if t.pc == 0x5000 then
      unless X86.firstDecode (X86.parcels s.mem s.pc) 15 == some (.ret, 1) do
        throw "unexpected x86-64 return"
      return (t, calls)
    runX t (if t.pc == coreAMD64EvalScriptBase then calls + 1 else calls) fuel

private def check (sigIndirect pkIndirect : Bool) (flags witness err : Word) : IO Unit := do
  let r : Nat → Word := fun i => match i with
    | 1 => 0x5000
    | 2 => 0x8000
    | 10 => 0x2000
    | 11 => 0x3000
    | 12 => witness
    | 13 => flags
    | 14 => 0x4800
    | 15 => err
    | _ => BitVec.ofNat 64 (0x9010 + i)
  let x : Nat → Word := fun i => match i with
    | 4 => 0x8008
    | 7 => 0x2000
    | 6 => 0x3000
    | 2 => witness
    | 1 => flags
    | 8 => 0x4800
    | 9 => err
    | _ => BitVec.ofNat 64 (0x9010 + i)
  let xm := initial coreAMD64VerifyScript coreAMD64EvalScript coreAMD64VerifyScriptBase
    coreAMD64EvalScriptBase [coreAMD64WitnessGuard, coreAMD64ZeroGuard, coreAMD64OneGuard,
      coreAMD64FalseGuard, coreAMD64TrueGuard] sigIndirect pkIndirect
  let rm := initial coreRV64VerifyScript coreRV64EvalScript coreRV64VerifyScriptBase
    coreRV64EvalScriptBase [coreRV64WitnessGuard, coreRV64ZeroGuard, coreRV64OneGuard,
      coreRV64FalseGuard, coreRV64TrueGuard] sigIndirect pkIndirect
  let rm : Memory := fun p =>
    if h : (p - coreRV64GuardAcquireBase).toNat < coreRV64GuardAcquire.size then
      coreRV64GuardAcquire[(p - coreRV64GuardAcquireBase).toNat]
    else if h : (p - coreRV64MemsetPLTBase).toNat < coreRV64MemsetPLT.size then
      coreRV64MemsetPLT[(p - coreRV64MemsetPLTBase).toNat]
    else rm p
  let rm := store64 rm coreRV64MemsetSlot 0x5200
  let expected : Word := if err == 0 then 0xffffffff else 2
  let (a, ac) ← IO.ofExcept (runX ⟨coreAMD64VerifyScriptBase, x, .unknown, xm, 0x6000⟩ 0 640)
  let fills := [0x7e09, 0x7e32, 0x7e89, 0x7eb2]
  let (b, bc) ← IO.ofExcept (runRV ⟨coreRV64VerifyScriptBase, r, rm⟩ 0 fills 640)
  unless ac == 2 && a.regs 0 == 0 && readLE a.mem 0x4000 4 == expected &&
      a.regs 4 == 0x8010 && a.fsBase == 0x6000 &&
      [3, 5, 12, 13, 14, 15].all (fun i => a.regs i == x i) do
    throw (IO.userError "Unexpected x86-64 empty script result or frame.")
  unless bc == 2 && b.regs 10 == 0 && readLE b.mem 0x4000 4 == expected &&
      [2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27].all (fun i => b.regs i == r i) do
    throw (IO.userError "Unexpected RV64 empty script result or frame.")

end CoreSpendCheck

/-- Vary each storage choice independently, both pointer arguments and three flag masks. -/
def main : IO Unit := do
  for sigIndirect in [false, true] do
    for pkIndirect in [false, true] do
      for witness in [0, 0x4400] do
        for err in [0, 0x4000] do
          for flags in [0, 1, 0x20e15] do
            CoreSpendCheck.check sigIndirect pkIndirect flags witness err
  IO.println "Both Core machines rejected all 48 empty-script cases after two EvalScript calls."
