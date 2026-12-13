import BtcLean.Impl.ISA.EvalImages
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.TokenizerImages
import BtcLean.Impl.ISA.RV64.Tactic
import BtcLean.Impl.ISA.X86.Tactic

/-!
  # Core's empty stack rejection and one-byte locking scripts

  Start VerifyScript with initialized local statics, two empty scripts,
  an optional error output and distinct saved register values. Both EvalScript
  calls execute their linked bodies. Check the resolved RV64 memset
  calls and both return frames. In the one-byte RV64 cases, also check
  the exact allocation requests, encoded numbers and sized deletes.
  Repeat with the linked operator new and a response at its malloc PLT target.
  Also let delete spill its link over the retired helper frame.
-/

namespace CoreSpendCheck

open BtcLean.Impl.ISA.TokenizerImages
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

private inductive Request where
  | fill (dest : Word)
  | alloc (size ptr link : Word)
  | free (ptr size : Word) (byte : Option Word)

-- Also execute the linked operator new on the successful path, with a
-- synthetic response only at its malloc PLT target. In the second call
-- the two saves reuse space that the serializer has already released.
private def runNew (entry : State) (ptr : Word) (s : State) : Nat → Except String State
  | 0 => .error "operator new fuel"
  | fuel + 1 => do
    let r := s.regs
    if s.pc == 0x616c0 then
      unless r 10 == entry.regs 10 && r 1 == coreRV64OperatorNewBase + 22 &&
          r 2 == entry.regs 2 - 16 && readLE s.mem (r 2) 8 == entry.regs 8 &&
          readLE s.mem (r 2 + 8) 8 == entry.regs 1 do
        throw "Incorrect malloc call or allocator saves."
      if entry.regs 1 == coreRV64StackMoveBase + 314 then
        unless readLE entry.mem (r 2) 8 == 0x5501 && readLE entry.mem (r 2 + 8) 8 == 0xc0ffee &&
            readLE s.mem (r 2) 8 == 0 && readLE s.mem (r 2 + 8) 8 != 0xc0ffee do
          throw "Expected operator new to overwrite the retired serializer slots."
      return ← runNew entry ptr ⟨r 1, fun i => if i == 10 then ptr else r i, s.mem⟩ fuel
    let some t := step s | throw s!"Unsupported operator new instruction at {s.pc}."
    if t.pc == entry.regs 1 then
      unless s.pc == coreRV64OperatorNewBase + 30 && t.regs 2 == entry.regs 2 &&
          t.regs 8 == entry.regs 8 && t.regs 10 == ptr do
        throw "Incorrect operator new return."
      return t
    runNew entry ptr t fuel

private def runRV (linkedNew spill : Bool) (s : State) (calls : Nat) (requests : List Request) :
    Nat → Except String (State × Nat)
  | 0 => .error "fuel"
  | fuel + 1 => do
    let r := s.regs
    if s.pc == coreRV64OperatorNewBase then
      let .alloc size ptr link :: rest := requests | throw "Unexpected operator new."
      let frame : Word := if size == 1 then 144 else 112
      unless r 10 == size && r 1 == link && r 2 == 0x8000 - 720 - 1744 - frame do
        throw "Incorrect allocation size, link or stack pointer."
      let t ← if linkedNew then runNew s ptr s 16
        else pure ⟨r 1, fun i => if i == 10 then ptr else r i, s.mem⟩
      return ← runRV linkedNew spill t calls rest fuel
    if s.pc == coreRV64SizedDeleteBase then
      let .free ptr size byte :: rest := requests | throw "Unexpected delete."
      for i in [:coreRV64SizedDelete.size] do
        unless s.mem (s.pc + BitVec.ofNat 64 i) == coreRV64SizedDelete[i]! do
          throw "Missing or changed sized delete entry."
      unless r 10 == ptr && r 11 == size do throw "Incorrect sized delete."
      if let some value := byte then
        unless readLE s.mem ptr 1 == value do throw "Incorrect serialized number."
      let link := coreRV64VerifyScriptBase + (if size == 1 then 448 else 472)
      unless r 2 == 0x8000 - 720 && r 1 == link do throw "Incorrect delete frame or link."
      -- The earlier P2SH return link is dead when the payload is released.
      if spill && size == 1 then
        unless readLE s.mem (r 2 - 8) 8 == coreRV64VerifyScriptBase + 888 do
          throw "Missing P2SH link in the retired frame."
      let out := if spill then store64 s.mem (r 2 - 8) link else s.mem
      return ← runRV linkedNew spill ⟨r 1, r, out⟩ calls rest fuel
    if s.pc == 0x5200 then
      unless r 28 == 0x5200 && r 6 == coreRV64MemsetPLTBase + 12 do
        throw "Unexpected memset stub state."
      let .fill dest :: rest := requests | throw "Unexpected additional memset call."
      unless r 10 == dest && r 11 == 0 && r 12 == 32 do throw "Unexpected memset arguments."
      let out : Memory := fun p => if (p - r 10).toNat < 32 then 0 else s.mem p
      return ← runRV linkedNew spill ⟨r 1, r, out⟩ calls rest fuel
    let some t := step s | throw s!"RV64 unsupported {s.pc} after {calls} calls"
    if t.pc == 0x5000 then
      unless requests.isEmpty do throw "Missing runtime call."
      unless readLE s.mem s.pc 2 == 0x8082 do throw "unexpected RV64 return"
      return (t, calls)
    runRV linkedNew spill t (if t.pc == coreRV64EvalScriptBase then calls + 1 else calls)
      requests fuel

private def runX (s : X86.State) (calls : Nat) : Nat → Except String (X86.State × Nat)
  | 0 => .error "fuel"
  | fuel + 1 => do
    let some t := X86.step s | throw s!"x86-64 unsupported {s.pc} after {calls} calls"
    if t.pc == 0x5000 then
      unless X86.firstDecode (X86.parcels s.mem s.pc) 15 == some (.ret, 1) do
        throw "unexpected x86-64 return"
      return (t, calls)
    runX t (if t.pc == coreAMD64EvalScriptBase then calls + 1 else calls) fuel

private def checkX (sigIndirect pkIndirect : Bool) (flags witness err : Word) : IO Unit := do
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
  let expected : Word := if err == 0 then 0xffffffff else 2
  let (a, ac) ← IO.ofExcept (runX ⟨coreAMD64VerifyScriptBase, x, .unknown, xm, 0x6000⟩ 0 640)
  unless ac == 2 && a.regs 0 == 0 && readLE a.mem 0x4000 4 == expected &&
      a.regs 4 == 0x8010 && a.fsBase == 0x6000 &&
      [3, 5, 12, 13, 14, 15].all (fun i => a.regs i == x i) do
    throw (IO.userError "Unexpected x86-64 empty script result or frame.")

private def overlay (m : Memory) (base : Word) (bytes : Array (BitVec 8)) : Memory :=
  fun p => if h : (p - base).toNat < bytes.size then bytes[(p - base).toNat] else m p

private def extra (m : Memory) : Memory :=
  let m := overlay m coreRV64SizedDeleteBase coreRV64SizedDelete
  let m := overlay m coreRV64OperatorNewBase coreRV64OperatorNew
  let m := overlay m coreRV64ScriptNumBase coreRV64ScriptNum
  let m := overlay m coreRV64StackMoveBase coreRV64StackMove
  let m := overlay m coreRV64StackCopyBase coreRV64StackCopy
  let m := overlay m coreRV64EvalDispatchBase coreRV64EvalDispatch
  let m := overlay m coreRV64InverseThreeBase coreRV64InverseThree
  let m := overlay m coreRV64VectorMaxBase coreRV64VectorMax
  let m := overlay m coreRV64VectorOverflowBase coreRV64VectorOverflow
  let m := overlay m coreRV64IsWitnessProgramBase coreRV64IsWitnessProgram
  let m := overlay m coreRV64IsPayToScriptHashBase coreRV64IsPayToScriptHash
  let m := overlay m coreRV64GetOpBase coreRV64GetOp
  m

private def checkRV (op : Option (Fin 17)) (sigIndirect pkIndirect : Bool)
    (flags witness err : Word) : IO Unit := do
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
  let fills : List Request := [0x7e09, 0x7e32, 0x7e89, 0x7eb2].map Request.fill
  let stack : List Request := [.alloc 24 0x5600 (coreRV64StackCopyBase + 446), .free 0x5600 24 none]
  let (rm, heap) := match op with
    | none => (rm, [])
    | some n =>
      let value := BitVec.ofNat 64 n.val
      let data := if pkIndirect then 0x3400 else 0x3000
      let m := storeLE 1 (extra rm) data (if n == 0 then 0 else 0x50 + value)
      let m := storeLE 4 m 0x301c (if pkIndirect then 30 else 1)
      let requests := if n != 0 then
        [.alloc 1 0x5500 (coreRV64ScriptNumBase + 192),
          .alloc 24 0x5600 (coreRV64StackMoveBase + 314), .free 0x5500 1 (some value),
          .free 0x5600 24 none]
        else stack
      (m, requests)
  -- The third witness choice contains one element whose byte vector is empty.
  let m := if witness == 0x4500 then
      store64 (store64 (store64 rm witness 0x4600) (witness + 8) 0x4618) (witness + 16) 0x4618
    else rm
  let unexpected := witness == 0x4500 && (flags &&& 0x800) != 0
  let status : Word := if op.getD 0 == 0 then 2 else if unexpected then 42 else 0
  let expected : Word := if err == 0 then 0xffffffff else status
  let verdict : Word := if status == 0 then 1 else 0
  let fuel := if op.isNone then 640 else 1800
  let (b, bc) ← IO.ofExcept
    (runRV false false ⟨coreRV64VerifyScriptBase, r, m⟩ 0 (fills ++ heap) fuel)
  unless bc == 2 && b.regs 10 == verdict && readLE b.mem 0x4000 4 == expected &&
      [2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27].all (fun i => b.regs i == r i) do
    throw (IO.userError s!"Unexpected RV64 result or frame for {op}, {flags}, {witness}, {err}.")

  if op.isSome then
    let (t, count) ← IO.ofExcept
      (runRV true false ⟨coreRV64VerifyScriptBase, r, m⟩ 0 (fills ++ heap) fuel)
    unless count == bc && t.regs 10 == verdict && readLE t.mem 0x4000 4 == expected &&
        [2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27].all (fun i => t.regs i == r i) do
      throw (IO.userError "Unexpected result after executing linked operator new.")
    if flags == 0x20e15 && sigIndirect && pkIndirect then
      let (out, visits) ← IO.ofExcept
        (runRV true true ⟨coreRV64VerifyScriptBase, r, m⟩ 0 (fills ++ heap) fuel)
      unless visits == bc && out.regs 10 == verdict && readLE out.mem 0x4000 4 == expected &&
          readLE out.mem (0x8000 - 720 - 8) 8 == coreRV64VerifyScriptBase + 472 &&
          [2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27].all (fun i => out.regs i == r i) do
        throw (IO.userError "Incorrect verdict or frame after delete reused the helper stack.")

end CoreSpendCheck

/-- Vary each storage choice independently, both pointer arguments and three flag masks. -/
def main : IO Unit := do
  for sigIndirect in [false, true] do
    for pkIndirect in [false, true] do
      for witness in [0, 0x4400] do
        for err in [0, 0x4000] do
          for flags in [0, 1, 0x20e15] do
            CoreSpendCheck.checkX sigIndirect pkIndirect flags witness err
            CoreSpendCheck.checkRV none sigIndirect pkIndirect flags witness err
  IO.println "Both Core machines rejected all 48 empty-script cases after two EvalScript calls."
  for n in List.finRange 17 do
    for sigIndirect in [false, true] do
      for pkIndirect in [false, true] do
        for witness in [0, 0x4400, 0x4500] do
          for err in [0, 0x4000] do
            for flags in [0, 1, 0x20e15] do
              CoreSpendCheck.checkRV (some n) sigIndirect pkIndirect flags witness err
  IO.println "Core RV64 passed 1,224 OP_0 through OP_16 verdict, payload and frame checks."
  IO.println "Both synthetic and linked operator new paths passed."
  IO.println "All 102 additional delete stack reuse cases passed."
