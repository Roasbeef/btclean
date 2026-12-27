import BtcLean.Impl.ISA.EvalImages
import BtcLean.Impl.ISA.MemmoveImage
import BtcLean.Impl.ISA.RV64.Replay
import BtcLean.Impl.ISA.RV64.Tactic
import BtcLean.Impl.ISA.RV64.VerifySavedWitness
import BtcLean.Impl.ISA.RV64.VerifyWitnessMemory
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.TokenizerImages
import BtcLean.Impl.ISA.X86.Replay
import BtcLean.Impl.ISA.X86.Tactic
import BtcLean.Impl.ISA.X86.VerifySavedWitness

/-!
  # Core's empty stack rejection, constants and RV64 operation limit

  Start VerifyScript with initialized local statics, two empty scripts,
  an optional error output and distinct saved register values. Both EvalScript
  calls execute their linked bodies. Check the resolved RV64 memset
  calls and both return frames. In the one-byte cases, also check
  the exact allocation requests, encoded numbers and sized deletes.
  Run the linked operator new with a response at its malloc PLT target.
  On RV64 also model operator new directly and exercise delete stack reuse.
  Check nonempty P2SH stack copies and all four delete requests on both ISAs.
  Use the proved RV64 and x86-64 replay steps between runtime calls.
  Check both operation counts and returns for OP_0 with trailing OP_NOPs.
  Check successful nonempty unlocking scripts through final empty stack rejection.
  Check both sides of the 201-operation limit with OP_NOP before OP_1.
  Exercise both witness layouts, malformed pushes and version boundaries.
  Check first-token failures in both scriptSig and scriptPubKey.
  Check OP_RETURN and base OP_CHECKSIGADD with arbitrary bytes after them.
  Check malformed pushes and the count limit after a prefix of OP_NOPs.
  Check 140 failing opcodes after OP_NOP and operation count priority.
  Check empty stack failures for 48 opcodes in both layouts.
  Check all 75 invalid or VERIF bytes on the active base path.
  Check all fifteen disabled opcodes with and without an error pointer.
  Check both sides of the 520-byte limit through the verifier return.
  Check nonempty stack copies and overwrite the released reader storage.
  With a suffix, check the next GetScriptOp return and the original stack item.
  For larger second reads, overwrite the freed buffer and check the replacement.
  Vary separator positions independently of operation counts and byte offsets.
  Test every opcode at counts 0, 200 and 201 after a successful reader return.
  Replay every table selector and decode its destination at two load addresses.
  Check two pushes through reader reuse or growth and both stack payload releases.
  Check single-push spends on both targets through both final releases and RET.
-/

namespace CoreSpendCheck

open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.Btcd.RiscV (Word Memory State storeLE store64 readLE step)

-- The page at `low` holds the unused stack below the caller's return address.
private def initial (verify eval : Array (BitVec 8)) (base entry : Word)
    (guards : List Word) (sigIndirect pkIndirect : Bool) (low : Word := 0x7000) : Memory :=
  let m : Memory := fun p =>
    if h : (p - base).toNat < verify.size then verify[(p - base).toNat]
    else if h : (p - entry).toNat < eval.size then eval[(p - entry).toNat]
    else if guards.contains p then 1
    else if (p - low).toNat < 4096 then 0x5a
    else 0
  let m := if sigIndirect then storeLE 4 (store64 m 0x2000 0x2400) 0x201c 29 else m
  let m := if pkIndirect then storeLE 4 (store64 m 0x3000 0x3400) 0x301c 29 else m
  let m := store64 (store64 m 0xd04a98 0x6028) 0x6028 0xc0ffee
  store64 (store64 m 0x4000 0xffffffff) (low + 0x1008) 0x5000

private inductive Request where
  | fill (dest : Word)
  | alloc (size ptr link : Word)
  | free (ptr size : Word) (byte : Option Word) (saved : Bool := false)
  | retire (ptr size stack link : Word)

-- Overwrite each retired allocation to detect stale reads.
private def cleared (m : Memory) (ptr : Word) (n : Nat) : Memory :=
  fun a => if (a - ptr).toNat < n then 0xa5 else m a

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

-- Keep the fill entry outside the 520-byte reader allocation at 0x5000.
private def fillTarget : Word := 0x5400

private def deleteCodeRV (s : State) : Except String Unit := do
  for i in [:coreRV64SizedDelete.size] do
    unless s.mem (s.pc + BitVec.ofNat 64 i) == coreRV64SizedDelete[i]! do
      throw "Missing or changed sized delete entry."

-- Keep writes in a finite map until a runtime transition supplies a new memory.
private def runRVSteps (target : Word) (linkedNew spill : Bool) (current : RV64.Replay)
    (calls : Nat)
    (requests : List Request) :
    Nat → Except String (State × Nat)
  | 0 => .error "fuel"
  | fuel + 1 => do
    let s := current.state
    let r := s.regs
    if s.pc == coreRV64OperatorNewBase then
      let .alloc size ptr link :: rest := requests | throw "Unexpected operator new."
      -- The deep copy allocates in VerifyScript after the first EvalScript returns.
      let frame : Word := if link == coreRV64VerifyScriptBase + 748 ||
          link == coreRV64VerifyScriptBase + 772 then 0
        else if link == coreRV64EvalScriptBase + 1214 then 1744
        else if link == coreRV64StackCopyBase + 152 || link == coreRV64GetOpBase + 318 then 1856
        else 1744 + (if size == 1 then 144 else 112)
      unless r 10 == size && r 1 == link && r 2 == 0x8000 - 720 - frame do
        throw "Incorrect allocation size, link or stack pointer."
      let t ← if linkedNew then runNew s ptr s 16
        else pure ⟨r 1, fun i => if i == 10 then ptr else r i, s.mem⟩
      return ← runRVSteps target linkedNew spill (.start t) calls rest fuel
    if s.pc == coreRV64SizedDeleteBase then
      if let .retire ptr size stack link :: rest := requests then
        deleteCodeRV s
        unless r 10 == ptr && r 11 == size && r 2 == stack && r 1 == link do
          throw "Incorrect internal delete request."
        let out := cleared s.mem ptr size.toNat
        return ← runRVSteps target linkedNew spill (.start ⟨link, r, out⟩) calls rest fuel
      let .free ptr size byte saved :: rest := requests | throw "Unexpected delete."
      deleteCodeRV s
      unless r 10 == ptr && r 11 == size do throw "Incorrect sized delete."
      if let some value := byte then
        unless readLE s.mem ptr 1 == value do throw "Incorrect serialized number."
      -- Only payload requests include the expected first byte. Either size may be 24.
      let offset : Word := if saved then (if byte.isSome then 402 else 424)
        else if byte.isSome then 448 else 472
      let link := coreRV64VerifyScriptBase + offset
      unless r 2 == 0x8000 - 720 && r 1 == link do throw "Incorrect delete frame or link."
      -- The earlier P2SH return link is dead when the payload is released.
      if spill && size == 1 then
        unless readLE s.mem (r 2 - 8) 8 == coreRV64VerifyScriptBase + 888 do
          throw "Missing P2SH link in the retired frame."
      let out := if spill then store64 s.mem (r 2 - 8) link else s.mem
      return ← runRVSteps target linkedNew spill (.start ⟨r 1, r, out⟩) calls rest fuel
    if s.pc == fillTarget then
      unless r 28 == fillTarget && r 6 == coreRV64MemsetPLTBase + 12 do
        throw "Unexpected memset stub state."
      let .fill dest :: rest := requests | throw "Unexpected additional memset call."
      unless r 10 == dest && r 11 == 0 && r 12 == 32 do throw "Unexpected memset arguments."
      let out : Memory := fun p => if (p - r 10).toNat < 32 then 0 else s.mem p
      return ← runRVSteps target linkedNew spill (.start ⟨r 1, r, out⟩) calls rest fuel
    let some after := current.next | throw s!"RV64 unsupported {s.pc} after {calls} calls"
    let t := after.state
    if t.pc == coreRV64EvalScriptBase && target == t.pc && calls == 1 then
      unless requests.isEmpty && t.regs 1 == coreRV64VerifyScriptBase + 328 do
        throw "Missing fill or wrong second interpreter link."
      return (t, calls + 1)
    if t.pc == target && target != coreRV64EvalScriptBase then
      unless requests.isEmpty do throw "Missing runtime call."
      unless readLE s.mem s.pc 2 == 0x8082 do throw "unexpected RV64 return"
      return (t, calls)
    let visits := if t.pc == coreRV64EvalScriptBase then calls + 1 else calls
    runRVSteps target linkedNew spill after visits requests fuel

private def runRVTo (target : Word) (linkedNew spill : Bool) (s : State) :=
  runRVSteps target linkedNew spill (.start s)

private def runRV := runRVTo 0x5000

private def overlay (m : Memory) (base : Word) (bytes : Array (BitVec 8)) : Memory :=
  fun p => if h : (p - base).toNat < bytes.size then bytes[(p - base).toNat] else m p

private def extraX (m : Memory) : Memory :=
  let m := overlay m coreAMD64OperatorNewBase coreAMD64OperatorNew
  let m := overlay m coreAMD64SizedDeleteBase coreAMD64SizedDelete
  let m := overlay m coreAMD64ScriptNumBase coreAMD64ScriptNum
  let m := overlay m coreAMD64StackMoveBase coreAMD64StackMove
  let m := overlay m coreAMD64StackCopyBase coreAMD64StackCopy
  let m := overlay m coreAMD64EvalDispatchBase coreAMD64EvalDispatch
  let m := overlay m coreAMD64IsPayToScriptHashBase coreAMD64IsPayToScriptHash
  let m := overlay m coreAMD64IsWitnessProgramBase coreAMD64IsWitnessProgram
  let m := overlay m coreAMD64GetOpBase coreAMD64GetOp
  m

private def fixture (m : Memory) (op : Option (Fin 17)) (pkIndirect : Bool)
    (witness flags err : Word) (copyLink numberLink moveLink : Word) :
    Memory × List Request × Word × Word :=
  let (m, heap) := match op with
    | none => (m, [])
    | some n =>
      let value := BitVec.ofNat 64 n.val
      let data := if pkIndirect then 0x3400 else 0x3000
      let m := storeLE 1 m data (if n == 0 then 0 else 0x50 + value)
      let m := storeLE 4 m 0x301c (if pkIndirect then 30 else 1)
      let requests : List Request := if n != 0 then
        [.alloc 1 0x5500 numberLink, .alloc 24 0x5600 moveLink,
          .free 0x5500 1 (some value), .free 0x5600 24 none]
        else [.alloc 24 0x5600 copyLink, .free 0x5600 24 none]
      (m, requests)
  -- The third witness choice contains one element whose byte vector is empty.
  let m := if witness == 0x4500 then
      store64 (store64 (store64 m witness 0x4600) (witness + 8) 0x4618) (witness + 16) 0x4618
    else m
  let unexpected := witness == 0x4500 && (flags &&& 0x800) != 0
  let status : Word := if op.getD 0 == 0 then 2 else if unexpected then 42 else 0
  (m, heap, if err == 0 then 0xffffffff else status, if status == 0 then 1 else 0)

private def resumeX (s : X86.State) (value : Word) : X86.State :=
  let sp := s.regs 4
  { s with
    pc := readLE s.mem sp 8
    regs := X86.put (X86.put s.regs 4 (sp + 8)) 0 value
    flags := .unknown }

-- Check the successful operator new path, including the save around malloc.
private def runNewX (entry : X86.State) (ptr link : Word) (s : X86.State) :
    Nat → Except String X86.State
  | 0 => .error "x86-64 operator new fuel"
  | fuel + 1 => do
    let sp := s.regs 4
    if s.pc == 0x5a5d8 then
      unless s.regs 7 == entry.regs 7 && sp == entry.regs 4 - 16 &&
          readLE s.mem sp 8 == coreAMD64OperatorNewBase + 28 &&
          readLE s.mem (sp + 8) 8 == entry.regs 3 do
        throw "Incorrect x86-64 malloc call or allocator saves."
      return ← runNewX entry ptr link (resumeX s ptr) fuel
    let some t := X86.step s | throw s!"Unsupported x86-64 operator new step at {s.pc}."
    if t.pc == link then
      unless s.pc == coreAMD64OperatorNewBase + 34 && t.regs 4 == entry.regs 4 + 8 &&
          t.regs 3 == entry.regs 3 && t.regs 0 == ptr do
        throw "Incorrect x86-64 operator new return."
      return t
    runNewX entry ptr link t fuel

private def deleteX (s : X86.State) (ptr size stack link : Word) : Except String Unit := do
  for i in [:coreAMD64SizedDelete.size] do
    unless s.mem (s.pc + BitVec.ofNat 64 i) == coreAMD64SizedDelete[i]! do
      throw "Missing or changed x86-64 sized delete entry."
  unless s.pc == coreAMD64SizedDeleteBase && s.regs 7 == ptr && s.regs 6 == size &&
      s.regs 4 == stack && readLE s.mem stack 8 == link do
    throw "Incorrect x86-64 sized delete, link or stack pointer."

private def runXSteps (target : Word) (current : X86.Replay) (calls : Nat)
    (requests : List Request) :
    Nat → Except String (X86.State × Nat)
  | 0 => .error "x86-64 fuel"
  | fuel + 1 => do
    let s := current.state
    if target != 0x5000 && s.pc == target then
      unless requests.isEmpty do throw "Missing x86-64 runtime request."
      return (s, calls)
    let sp := s.regs 4
    if s.pc == coreAMD64OperatorNewBase then
      let .alloc size ptr link :: rest := requests | throw "Unexpected x86-64 operator new."
      let expected : Word := if link == coreAMD64VerifyScriptBase + 1302 ||
          link == coreAMD64VerifyScriptBase + 1342 then 0x27d08
        else if link == coreAMD64EvalScriptBase + 1824 then 0x275b8
        else if link == coreAMD64GetOpBase + 409 then 0x27558
        else if link == coreAMD64StackCopyBase + 206 then 0x27548
        else if size == 1 then 0x27538
        else if link == coreAMD64StackMoveBase + 400 then 0x27558 else 0x27548
      unless s.regs 7 == size && sp == expected && readLE s.mem sp 8 == link do
        throw "Incorrect x86-64 allocation size, link or stack pointer."
      let t ← runNewX s ptr link s 20
      return ← runXSteps target (.start t) calls rest fuel
    if s.pc == coreAMD64SizedDeleteBase then
      if let .retire ptr size stack link :: rest := requests then
        deleteX s ptr size stack link
        let out := cleared s.mem ptr size.toNat
        return ← runXSteps target (.start (resumeX { s with mem := out } 0)) calls rest fuel
      let .free ptr size byte saved :: rest := requests | throw "Unexpected x86-64 delete."
      -- A payload can also be 24 bytes. Only payload requests specify its first byte.
      let offset : Word := if saved then (if byte.isSome then 692 else 725)
        else if byte.isSome then 798 else 836
      deleteX s ptr size 0x27d08 (coreAMD64VerifyScriptBase + offset)
      if let some value := byte then
        unless readLE s.mem ptr 1 == value do throw "Incorrect x86-64 stack byte."
      return ← runXSteps target (.start (resumeX s 0)) calls rest fuel
    let some after := current.next | throw s!"x86-64 unsupported {s.pc} after {calls} calls"
    let t := after.state
    if t.pc == 0x5000 then
      unless target == 0x5000 && requests.isEmpty do throw "Unexpected x86-64 return."
      unless X86.firstDecode (X86.parcels s.mem s.pc) 15 == some (.ret, 1) do
        throw "unexpected x86-64 return"
      return (t, calls)
    runXSteps target after (if t.pc == coreAMD64EvalScriptBase then calls + 1 else calls)
      requests fuel

private def runXTo (target : Word) (s : X86.State) :=
  runXSteps target (.start s)

-- Compare the exact arguments and all populated intervals of the
-- closed OP_1 examples with the independent finite replay setup.
private def checkWitness (arch : String) (count : Nat) (entry regs : Nat → Word)
    (m : Memory) (parts : List RV64.EngineWitness.Segment) : IO Unit := do
  for j in [:count] do
    unless entry j == regs j do
      throw (IO.userError s!"{arch} Core OP_1 fixture disagrees at register {j}.")
  for seg in parts do
    for i in [:seg.size] do
      let a := seg.start + BitVec.ofNat 64 i
      unless m a == seg.byte i do
        throw (IO.userError s!"{arch} Core OP_1 fixture disagrees at {a}.")
  IO.println s!"{arch} Core OP_1 fixture matched the registers and all populated intervals."

private def xFixture (op : Option (Fin 17)) (sigIndirect pkIndirect : Bool)
    (flags witness err : Word) :
    (Nat → Word) × Memory × List Request × Word × Word :=
  let x : Nat → Word := fun i => match i with
    | 4 => 0x28008
    | 7 => 0x2000
    | 6 => 0x3000
    | 2 => witness
    | 1 => flags
    | 8 => 0x4800
    | 9 => err
    | _ => BitVec.ofNat 64 (0x29010 + i)
  let xm := initial coreAMD64VerifyScript coreAMD64EvalScript coreAMD64VerifyScriptBase
    coreAMD64EvalScriptBase [coreAMD64WitnessGuard, coreAMD64ZeroGuard, coreAMD64OneGuard,
      coreAMD64FalseGuard, coreAMD64TrueGuard] sigIndirect pkIndirect 0x27000
  let (m, heap, expected, verdict) := fixture (if op.isSome then extraX xm else xm)
    op pkIndirect witness flags err (coreAMD64StackCopyBase + 540)
    (coreAMD64ScriptNumBase + 262) (coreAMD64StackMoveBase + 400)
  (x, m, heap, expected, verdict)

private def checkX (op : Option (Fin 17)) (sigIndirect pkIndirect : Bool)
    (flags witness err : Word) : IO Unit := do
  let (x, m, heap, expected, verdict) := xFixture op sigIndirect pkIndirect flags witness err
  if op == some 1 && !sigIndirect && !pkIndirect && flags == 0 && witness == 0 && err == 0x4000 then
    checkWitness "x86-64" 48 x X86.VerifyWitness.regs m X86.VerifyWitness.parts
  let fuel := if op.isNone then 640 else 1800
  let (a, ac) ← IO.ofExcept (runXTo 0x5000
    ⟨coreAMD64VerifyScriptBase, x, .unknown, m, 0x6000⟩ 0 heap fuel)
  unless ac == 2 && a.regs 0 == verdict && readLE a.mem 0x4000 4 == expected &&
      a.regs 4 == 0x28010 && a.fsBase == 0x6000 &&
      [3, 5, 12, 13, 14, 15].all (fun i => a.regs i == x i) do
    throw (IO.userError s!"Unexpected x86-64 result or frame for {op}, {flags}, {witness}, {err}.")

-- Check both copied headers and the byte adjacent to the saved payload.
private def savedReturnX (r : Nat → Word) (m : Memory) (heap : List Request)
    (value pair expected verdict : Word) : IO Unit := do
  let base := coreAMD64VerifyScriptBase
  let sp : Word := 0x28008 - 2632
  let requests := heap.take 2 ++ [.alloc 24 0x5700 (base + 1302), .alloc 1 0x5800 (base + 1342)]
  let (s, calls) ← IO.ofExcept (runXTo (base + 408)
    ⟨base, r, .unknown, m, 0x6000⟩ 0 requests 1800)
  let header := fun (at' ptr size : Word) => readLE s.mem at' 8 == ptr &&
    readLE s.mem (at' + 8) 8 == ptr + size && readLE s.mem (at' + 16) 8 == ptr + size
  unless calls == 1 && s.regs 4 == sp + 1872 && s.regs 5 == sp + 2624 && s.regs 15 == r 9 &&
      s.fsBase == 0x6000 && readLE s.mem (sp + 1896) 4 == 1 &&
      header (sp + 1984) 0x5600 24 && header (sp + 2016) 0x5700 24 &&
      header 0x5600 0x5500 1 && header 0x5700 0x5800 1 &&
      readLE s.mem 0x5500 1 == value && readLE s.mem 0x5800 1 == value &&
      readLE s.mem 0x5800 2 == pair && s.mem 0x5801 == m 0x5801 do
    throw (IO.userError s!"Wrong x86-64 stack copy for OP_{value.toNat}.")
  let releases : List Request :=
    [.free 0x5800 1 (some value) true, .free 0x5700 24 none true] ++ heap.drop 2
  let (t, visits) ← IO.ofExcept (runXTo 0x5000 s calls releases 1500)
  unless visits == 2 && t.regs 0 == verdict && readLE t.mem 0x4000 4 == expected &&
      t.regs 4 == 0x28010 && t.fsBase == 0x6000 &&
      [3, 5, 12, 13, 14, 15].all (fun i => t.regs i == r i) do
    throw (IO.userError s!"Wrong x86-64 saved stack return for OP_{value.toNat}.")

-- Save a numeric unlocking stack before evaluating the locking script.
private def checkSavedX (n : Fin 17) (indirect : Bool) (flags witness err : Word)
    (empty : Bool := false) : IO Unit := do
  let (r, m, heap, expected, verdict) := xFixture (some n) indirect false flags witness err
  let data : Word := if indirect then 0x2400 else 0x2000
  let value := BitVec.ofNat 64 n.val
  let m := storeLE 4 (storeLE 1 m data (80 + value)) 0x201c (if indirect then 30 else 1)
  let m := if empty then storeLE 4 m 0x301c 0 else storeLE 1 m 0x3000 97
  let m := store64 (store64 (store64 (store64 m 0x5700 1) 0x5708 2) 0x5710 3) 0x5800 0xabcd
  savedReturnX r m heap value (0xab00 + value) expected verdict

-- Use the same initialized bytes as the first example and swap
-- the script arguments so OP_1 runs in the first interpreter.
private def checkSavedExample : IO Unit := do
  let (r, m, heap, expected, verdict) := xFixture (some 1) false false 1 0 0x4000
  let args := X86.put (X86.put r 7 (r 6)) 6 (r 7)
  checkWitness "x86-64 saved" 48 args X86.VerifySavedWitness.regs m X86.VerifyWitness.parts
  savedReturnX args m heap 1 1 expected verdict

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

private def rvFixture (op : Option (Fin 17)) (sigIndirect pkIndirect : Bool)
    (flags witness err : Word) :
    (Nat → Word) × Memory × List Request × List Request × Word × Word :=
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
  let rm := store64 rm coreRV64MemsetSlot fillTarget
  let fills : List Request := [0x7e09, 0x7e32, 0x7e89, 0x7eb2].map Request.fill
  let (m, heap, expected, verdict) := fixture (if op.isSome then extra rm else rm)
    op pkIndirect witness flags err (coreRV64StackCopyBase + 446)
    (coreRV64ScriptNumBase + 192) (coreRV64StackMoveBase + 314)
  (r, m, fills, heap, expected, verdict)

-- Replay the closed RV64 P2SH example with the unmodified OP_1 memory.
private def checkSavedRV : IO Unit := do
  let base := coreRV64VerifyScriptBase
  let (r, m, fills, heap, expected, verdict) := rvFixture (some 1) false false 1 0 0x4000
  let args := fun i => if i == 10 then r 11 else if i == 11 then r 10 else r i
  checkWitness "RV64 saved" 32 args RV64.VerifySavedWitness.regs m RV64.VerifyWitness.parts
  let copy := [Request.alloc 24 0x5700 (base + 748), .alloc 1 0x5800 (base + 772)]
  let releases := [Request.free 0x5800 1 (some 1) true, .free 0x5700 24 none true] ++ heap.drop 2
  let (s, calls) ← IO.ofExcept (runRVTo coreRV64EvalScriptBase false false
    ⟨base, args, m⟩ 0 (fills.take 2 ++ heap.take 2 ++ copy ++ fills.drop 2) 2200)
  let sp : Word := 0x8000 - 720
  let header := fun (a ptr size : Word) => readLE s.mem a 8 == ptr &&
    readLE s.mem (a + 8) 8 == ptr + size && readLE s.mem (a + 16) 8 == ptr + size
  unless calls == 2 && s.regs 2 == sp && header (sp + 56) 0x5600 24 &&
      header (sp + 80) 0x5700 24 && header 0x5600 0x5500 1 && header 0x5700 0x5800 1 &&
      readLE s.mem 0x5500 1 == 1 && readLE s.mem 0x5800 2 == 1 do
    throw (IO.userError "Wrong RV64 saved example stack copy.")
  let (t, visits) ← IO.ofExcept (runRV false false s calls releases 1800)
  unless visits == 2 && t.regs 10 == verdict && readLE t.mem 0x4000 4 == expected &&
      [2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27].all (fun i => t.regs i == args i) do
    throw (IO.userError "Unexpected RV64 saved example status or caller registers.")

private def checkRV (op : Option (Fin 17)) (sigIndirect pkIndirect : Bool)
    (flags witness err : Word) : IO Unit := do
  let (r, m, fills, heap, expected, verdict) :=
    rvFixture op sigIndirect pkIndirect flags witness err
  if op == some 1 && !sigIndirect && !pkIndirect && flags == 0 && witness == 0 && err == 0x4000 then
    checkWitness "RV64" 32 r RV64.VerifyWitness.regs m RV64.VerifyWitness.parts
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

-- Stop before each allocation used to save the P2SH stack.
private def stackRequest (s : State) : Nat → Except String State
  | 0 => .error "P2SH stack copy request fuel."
  | fuel + 1 => do
    if s.pc == coreRV64OperatorNewBase then return s
    let some t := step s | throw s!"Unexpected instruction before stack copy at {s.pc}."
    stackRequest t fuel

-- The first interpreter allocates an encoded byte and its stack element.
private def checkNumericUnlock (count : Nat) (n : Fin 17) (flags witness err : Word)
    (locking : Nat := 0) : IO Unit := do
  let indirect := decide (count + 1 > 28)
  let external := decide (locking > 28)
  let (r, m, fills, heap, expected, verdict) :=
    rvFixture (some n) indirect external flags witness err
  let start : Word := if indirect then 0x2400 else 0x2000
  let bytes : Memory := fun a =>
    let i := (a - start).toNat
    if i < count then 97 else if i == count then 80 + BitVec.ofNat 8 n.val else m a
  let m := storeLE 4 bytes 0x201c (BitVec.ofNat 64 (count + 1 + if indirect then 29 else 0))
  let dst : Word := if external then 0x3400 else 0x3000
  let script : Memory := fun a => if (a - dst).toNat < locking then 97 else m a
  let m := storeLE 4 script 0x301c (BitVec.ofNat 64 (locking + if external then 29 else 0))
  -- The saved vector starts with three nonzero pointers so every clear is observable.
  let m := if flags &&& 1 == 0 then m
    else store64 (store64 (store64 (store64 m 0x5700 1) 0x5708 2) 0x5710 3) 0x5800 0xabcd
  let (s, calls) ← IO.ofExcept (runRVTo (coreRV64VerifyScriptBase + 224) true false
    ⟨coreRV64VerifyScriptBase, r, m⟩ 0 (fills.take 2 ++ heap.take 2) (1800 + 220 * count))
  let sp : Word := 0x8000 - 720
  let chosen := if witness == 0 then coreRV64VerifyScriptBase + 0x6c32ce else witness
  unless calls == 1 && s.regs 2 == sp && s.regs 10 == 1 && s.regs 26 == sp + 56 &&
      s.regs 18 == chosen && s.regs 9 == flags && s.regs 23 == r 11 &&
      readLE s.mem (sp - 1744 + 72) 8 == BitVec.ofNat 64 count &&
      readLE s.mem 0x4000 4 == (if err == 0 then 0xffffffff else 0) &&
      readLE s.mem (sp + 56) 8 == 0x5600 && readLE s.mem (sp + 64) 8 == 0x5618 &&
      readLE s.mem (sp + 72) 8 == 0x5618 && readLE s.mem 0x5600 8 == 0x5500 &&
      readLE s.mem 0x5608 8 == 0x5501 && readLE s.mem 0x5610 8 == 0x5501 &&
      readLE s.mem 0x5500 1 == BitVec.ofNat 64 n.val &&
      [80, 88, 96].all (fun off => readLE s.mem (sp + off) 8 == 0) do
    throw (IO.userError s!"Incorrect first stack after {count} OP_NOPs and OP_{n.val}.")
  if flags &&& 1 == 0 then
    let (t, visits) ← IO.ofExcept (runRVTo coreRV64EvalScriptBase true false
      s calls (fills.drop 2) 300)
    unless visits == 2 && t.regs 11 == r 11 && t.regs 10 == sp + 56 &&
        t.regs 12 == flags && t.regs 18 == chosen && readLE t.mem (sp + 8) 8 == 0 &&
        [56, 64, 72, 80, 88, 96].all
          (fun off => readLE t.mem (sp + off) 8 == readLE s.mem (sp + off) 8) &&
        [0x5600, 0x5608, 0x5610].all (fun a => readLE t.mem a 8 == readLE s.mem a 8) &&
        readLE t.mem 0x5500 1 == BitVec.ofNat 64 n.val do
      throw (IO.userError "The locking script received the wrong stack or witness.")
    let (back, returned) ← IO.ofExcept (runRVTo (coreRV64VerifyScriptBase + 328) true false
      t visits [] (1600 + 220 * locking))
    unless returned == 2 && back.regs 10 == 1 &&
        (locking == 0 || readLE back.mem (sp - 1744 + 72) 8 == BitVec.ofNat 64 locking) &&
        [56, 64, 72, 80, 88, 96].all
          (fun off => readLE back.mem (sp + off) 8 == readLE s.mem (sp + off) 8) &&
        [0x5600, 0x5608, 0x5610].all (fun a => readLE back.mem a 8 == readLE s.mem a 8) &&
        readLE back.mem 0x5500 1 == BitVec.ofNat 64 n.val do
      throw (IO.userError s!"Incorrect stack after {locking} locking OP_NOPs.")
    let (u, total) ← IO.ofExcept (runRV true false back returned (heap.drop 2) 1600)
    unless total == 2 && u.regs 10 == 1 &&
        readLE u.mem 0x4000 4 == (if err == 0 then 0xffffffff else 0) &&
        [2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27].all (fun i => u.regs i == r i) do
      throw (IO.userError "The locking script did not preserve the true stack item.")
  else
    let call ← IO.ofExcept (stackRequest s 32)
    unless call.regs 1 == coreRV64VerifyScriptBase + 748 && call.regs 2 == sp &&
        call.regs 10 == 24 && call.regs 18 == chosen && call.regs 26 == sp + 56 &&
        call.regs 22 == 0x5600 && call.regs 27 == 0x5618 &&
        readLE call.mem sp 8 == 24 && readLE call.mem (sp + 8) 8 == 1 &&
        [56, 64, 72, 80, 88, 96].all
          (fun off => readLE call.mem (sp + off) 8 == readLE s.mem (sp + off) 8) &&
        [0x5600, 0x5608, 0x5610].all (fun a => readLE call.mem a 8 == readLE s.mem a 8) &&
        readLE call.mem 0x5500 1 == BitVec.ofNat 64 n.val do
      throw (IO.userError "Wrong P2SH stack allocation or source.")
    let next ← IO.ofExcept (runNew call 0x5700 call 16)
    unless readLE next.mem (sp - 16) 8 == call.regs 8 &&
        readLE next.mem (sp - 8) 8 == coreRV64VerifyScriptBase + 748 &&
        readLE next.mem 0x5700 8 == 1 && readLE next.mem 0x5708 8 == 2 &&
        readLE next.mem 0x5710 8 == 3 do
      throw (IO.userError "Incorrect operator new saves or initial copy storage.")
    let payload ← IO.ofExcept (stackRequest next 32)
    unless payload.regs 1 == coreRV64VerifyScriptBase + 772 && payload.regs 2 == sp &&
        payload.regs 10 == 1 && payload.regs 18 == chosen && payload.regs 26 == sp + 56 &&
        payload.regs 21 == 0x5700 && payload.regs 22 == 0x5600 &&
        payload.regs 25 == 1 && payload.regs 27 == 0x5618 &&
        readLE payload.mem sp 8 == 24 && readLE payload.mem (sp + 8) 8 == 1 &&
        readLE payload.mem (sp + 16) 8 == 0x5700 &&
        [0x5700, 0x5708, 0x5710].all (fun a => readLE payload.mem a 8 == 0) &&
        [0x5600, 0x5608, 0x5610].all (fun a => readLE payload.mem a 8 == readLE s.mem a 8) &&
        readLE payload.mem 0x5500 1 == BitVec.ofNat 64 n.val do
      throw (IO.userError "Wrong P2SH payload allocation or source.")
    let copy ← IO.ofExcept (runNew payload 0x5800 payload 16)
    unless readLE copy.mem (sp - 16) 8 == payload.regs 8 &&
        readLE copy.mem (sp - 8) 8 == coreRV64VerifyScriptBase + 772 &&
        readLE copy.mem 0x5800 2 == 0xabcd do
      throw (IO.userError "Incorrect payload allocation saves or initial data.")
    let (t, visits) ← IO.ofExcept (runRVTo coreRV64EvalScriptBase true false
      copy calls (fills.drop 2) 300)
    let intact := fun u : State =>
      u.regs 18 == chosen && readLE u.mem (sp + 8) 8 == 1 &&
        [56, 64, 72].all (fun off => readLE u.mem (sp + off) 8 == readLE s.mem (sp + off) 8) &&
        readLE u.mem (sp + 80) 8 == 0x5700 && readLE u.mem (sp + 88) 8 == 0x5718 &&
        readLE u.mem (sp + 96) 8 == 0x5718 && readLE u.mem 0x5700 8 == 0x5800 &&
        readLE u.mem 0x5708 8 == 0x5801 && readLE u.mem 0x5710 8 == 0x5801 &&
        [0x5600, 0x5608, 0x5610].all (fun a => readLE u.mem a 8 == readLE s.mem a 8) &&
        readLE u.mem 0x5500 1 == BitVec.ofNat 64 n.val &&
        readLE u.mem 0x5800 2 == 0xab00 + BitVec.ofNat 64 n.val
    unless visits == 2 && t.regs 11 == r 11 && t.regs 10 == sp + 56 &&
        t.regs 12 == flags && intact t do
      throw (IO.userError "Wrong saved P2SH stack, source or copied byte.")
    let (back, returned) ← IO.ofExcept (runRVTo (coreRV64VerifyScriptBase + 328) true false
      t visits [] (1600 + 220 * locking))
    unless returned == 2 && back.regs 10 == 1 && back.regs 26 == sp + 56 &&
        (locking == 0 || readLE back.mem (sp - 1744 + 72) 8 == BitVec.ofNat 64 locking) &&
        intact back do
      throw (IO.userError s!"Wrong P2SH stack after {locking} locking OP_NOPs.")
    -- Delete the saved payload and vector before the source allocations.
    let requests := [Request.free 0x5800 1 (some (BitVec.ofNat 64 n.val)) true,
      .free 0x5700 24 none true] ++ heap.drop 2
    let (u, total) ← IO.ofExcept (runRV true false back returned requests 1600)
    unless total == 2 && u.regs 10 == verdict && readLE u.mem 0x4000 4 == expected &&
        [2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27].all (fun i => u.regs i == r i) do
      throw (IO.userError "Incorrect P2SH verdict, status or caller registers after four deletes.")

-- Both calls succeed. The verifier tests the final stack and any unexpected witness.
private def checkNopUnlock (count : Nat) (pkIndirect : Bool) (flags witness err : Word)
    (op : Option (Fin 17) := none) (prefixCount : Nat := 0) : IO Unit := do
  let indirect := decide (count > 28)
  let (r, m, fills, heap, expected, verdict) := rvFixture op indirect pkIndirect flags witness err
  let m := if op.isSome then m else extra m
  let m := match op with
    | none => m
    | some n =>
      let dst : Word := if pkIndirect then 0x3400 else 0x3000
      let bytes : Memory := fun a =>
        let i := (a - dst).toNat
        if i < prefixCount then 97
        else if i == prefixCount then 80 + BitVec.ofNat 8 n.val else m a
      storeLE 4 bytes 0x301c (BitVec.ofNat 64 (prefixCount + 1 + if pkIndirect then 29 else 0))
  let start : Word := if indirect then 0x2400 else 0x2000
  let bytes : Memory := fun a => if (a - start).toNat < count then 97 else m a
  let m := storeLE 4 bytes 0x201c (BitVec.ofNat 64 (count + if indirect then 29 else 0))
  let (s, calls) ← IO.ofExcept (runRVTo coreRV64EvalScriptBase true false
    ⟨coreRV64VerifyScriptBase, r, m⟩ 0 fills (1800 + 220 * count))
  let sp : Word := 0x8000 - 720
  let chosen := if witness == 0 then coreRV64VerifyScriptBase + 0x6c32ce else witness
  -- These synthetic fills preserve the retired interpreter frame. Its count
  -- distinguishes this replay from an accidentally empty unlocking script.
  unless readLE s.mem (sp - 1744 + 72) 8 == BitVec.ofNat 64 count do
    throw (IO.userError s!"Missing {count} unlocking OP_NOPs at the second call.")
  unless calls == 2 && s.regs 10 == sp + 56 && s.regs 11 == 0x3000 &&
      s.regs 18 == chosen && readLE s.mem (sp + 8) 8 == (flags &&& 1) &&
      readLE s.mem 0x4000 4 == (if err == 0 then 0xffffffff else 0) &&
      [56, 64, 72, 80, 88, 96].all (fun off => readLE s.mem (sp + off) 8 == 0) do
    throw (IO.userError s!"Incorrect locking entry after {count} unlocking OP_NOPs.")
  let (t, visits) ← IO.ofExcept (runRV true false s calls heap (1800 + 220 * prefixCount))
  unless visits == 2 && t.regs 10 == verdict && readLE t.mem 0x4000 4 == expected &&
      (op.isNone || readLE t.mem (sp - 1744 + 72) 8 == BitVec.ofNat 64 prefixCount) &&
      [2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27].all (fun i => t.regs i == r i) do
    throw (IO.userError s!"Incorrect return with {count} and {prefixCount} OP_NOPs.")

-- Verify that the interpreter consumed the suffix on both targets.
-- At count 202 the operation limit takes precedence over the stack value.
private def checkNumberNops (value : Fin 17) (n : Nat) : IO Unit := do
  let indirect := decide (n + 1 > 28)
  let start : Word := if indirect then 0x3400 else 0x3000
  let extend := fun (m : Memory) =>
    let bytes : Memory := fun a => if (a - (start + 1)).toNat < n then 0x61 else m a
    storeLE 4 bytes 0x301c (BitVec.ofNat 64 (n + 1 + if indirect then 29 else 0))
  let count := BitVec.ofNat 64 n
  let expected : Word := if n > 201 then 6 else if value == 0 then 2 else 0
  let verdict : Word := if expected == 0 then 1 else 0
  let flags : Word := if value == 0 then 1 else 0x20e15
  let fuel := 1800 + n * 300
  let (r, m, fills, heap, _, _) := rvFixture (some value) false indirect flags 0 0x4000
  let (b, calls) ← IO.ofExcept
    (runRV true false ⟨coreRV64VerifyScriptBase, r, extend m⟩ 0 (fills ++ heap) fuel)
  unless calls == 2 && b.regs 10 == verdict && readLE b.mem 0x4000 4 == expected &&
      readLE b.mem (0x8000 - 720 - 1744 + 72) 8 == count &&
      [2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27].all (fun i => b.regs i == r i) do
    throw (IO.userError s!"Unexpected RV64 return after OP_{value} and {n} NOPs.")
  let (x, xm, allocations, _, _) := xFixture (some value) false indirect flags 0 0x4000
  let (a, visits) ← IO.ofExcept (runXTo 0x5000
    ⟨coreAMD64VerifyScriptBase, x, .unknown, extend xm, 0x6000⟩ 0 allocations fuel)
  unless visits == 2 && a.regs 0 == verdict && readLE a.mem 0x4000 4 == expected &&
      readLE a.mem (0x28008 - 2632 + 100) 4 == count &&
      a.regs 4 == 0x28010 && a.fsBase == 0x6000 &&
      [3, 5, 12, 13, 14, 15].all (fun i => a.regs i == x i) do
    throw (IO.userError s!"Unexpected x86-64 return after OP_{value} and {n} NOPs.")

-- A 28-byte prevector still fits inline. Larger scripts use the external buffer.
private def checkNops (count : Nat) : IO Unit := do
  let indirect := decide (count + 1 > 28)
  let (r, m, fills, heap, _, _) := rvFixture (some 1) false indirect 0 0 0x4000
  let start : Word := if indirect then 0x3400 else 0x3000
  let data : Memory := fun a =>
    let i := (a - start).toNat
    if i < count then 0x61 else if i == count then 0x51 else m a
  let m := storeLE 4 data 0x301c (BitVec.ofNat 64 (count + 1 + if indirect then 29 else 0))
  let (requests, expected, verdict) : List Request × Word × Word :=
    if count > 201 then (fills, 6, 0) else (fills ++ heap, 0, 1)
  let (b, calls) ← IO.ofExcept
    (runRV true false ⟨coreRV64VerifyScriptBase, r, m⟩ 0 requests (1800 + count * 220))
  unless calls == 2 && b.regs 10 == verdict && readLE b.mem 0x4000 4 == expected &&
      [2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27].all (fun i => b.regs i == r i) do
    throw (IO.userError s!"Unexpected RV64 result or frame with {count} OP_NOPs before OP_1.")

-- These failures skip the remaining instructions and need no allocation.
private def checkFirstError (unlock : Bool) (bytes : List UInt8) (indirect : Bool)
    (err status : Word) (fuel : Nat := 1800) : IO Unit := do
  let (r, m, fills, _, _, _) := if unlock then
      rvFixture (some 1) indirect true 0x20e15 0x4400 err
    else rvFixture (some 1) false indirect 0 0 err
  let obj : Word := if unlock then 0x2000 else 0x3000
  let start := if indirect then obj + 0x400 else obj
  let data : Memory := fun a =>
    match bytes[(a - start).toNat]? with
    | some byte => BitVec.ofNat 8 byte.toNat
    | none => m a
  let m := storeLE 4 data (obj + 28) (BitVec.ofNat 64 (bytes.length + if indirect then 29 else 0))
  let expected : Word := if err == 0 then 0xffffffff else status
  let expectedCalls := if unlock then 1 else 2
  let requests := if unlock then fills.take 2 else fills
  let (b, calls) ← IO.ofExcept
    (runRV true false ⟨coreRV64VerifyScriptBase, r, m⟩ 0 requests fuel)
  unless calls == expectedCalls && b.regs 10 == 0 && readLE b.mem 0x4000 4 == expected &&
      [2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27].all (fun i => b.regs i == r i) do
    throw (IO.userError s!"Unexpected RV64 failure on {(unlock, bytes, indirect, err)}.")

-- Stop at the reader return or copy entry while the source vector is live.
-- Cache writes across long payload copies between allocator responses.
private def readerReplay (target n : Word) (allocated : Bool) (run : RV64.Replay) :
    Nat → Except String State
  | 0 => .error "Reader execution fuel."
  | fuel + 1 => do
    let s := run.state
    if s.pc == target then
      unless allocated do throw "Missing payload allocation."
      return s
    if s.pc == coreRV64OperatorNewBase then
      unless !allocated && s.regs 10 == n && s.regs 1 == coreRV64GetOpBase + 318 &&
          s.regs 2 == 0x8000 - 720 - 1744 - 112 do
        throw "Unexpected payload allocation."
      let t ← runNew s 0x5000 s 16
      return ← readerReplay target n true (.start t) fuel
    let some t := run.next | throw s!"Unsupported instruction after reader entry at {s.pc}."
    readerReplay target n allocated t fuel

private def readerSteps (target n : Word) (allocated : Bool) (s : State) :=
  readerReplay target n allocated (.start s)

-- Check the two allocation links and the resolved bulk copy separately.
-- The second insertion releases the original header after relocating it.
private def copyStepsAt (append : Option Word) (n : Nat) (s : State) (calls : Nat) :
    Nat → Except String State
  | 0 => .error "Stack copy return fuel."
  | fuel + 1 => do
    let r := s.regs
    let len := BitVec.ofNat 64 n
    let sp : Word := 0x8000 - 720 - 1744 - 112
    let source := append.getD 0x5000
    let dest : Word := if append.isSome then 0x9600 else 0x5800
    let afterMove := if n == 1 then 2 else 3
    if s.pc == coreRV64OperatorNewBase then
      let (link, size, ptr) : Word × Word × Word :=
        if calls != 0 then (152, len, dest)
        else if append.isSome then (446, 48, 0x9400) else (446, 24, 0x5600)
      unless calls < 2 && r 1 == coreRV64StackCopyBase + link && r 2 == sp && r 10 == size do
        throw "Unexpected stack helper allocation."
      let t ← runNew s ptr s 16
      return ← copyStepsAt append n t (calls + 1) fuel
    if s.pc == 0x5300 then
      unless calls == 2 && n > 1 && r 1 == coreRV64StackCopyBase + 196 && r 2 == sp &&
          r 6 == coreRV64MemmovePLTBase + 12 && r 28 == 0x5300 && r 10 == dest &&
          r 11 == source && r 12 == len do
        throw "Unexpected resolved memmove request."
      let moved : Memory := fun a =>
        let offset := a - r 10
        if offset.toNat < n then s.mem (r 11 + offset) else s.mem a
      let resume := fun j => if j == 11 || j == 12 then 0xdead else r j
      return ← copyStepsAt append n ⟨r 1, resume, moved⟩ (calls + 1) fuel
    if s.pc == coreRV64SizedDeleteBase then
      unless append.isSome && calls == afterMove && r 1 == coreRV64StackCopyBase + 356 &&
          r 2 == sp && r 10 == 0x5600 && r 11 == 24 do
        throw "Unexpected old header release."
      deleteCodeRV s
      return ← copyStepsAt append n ⟨r 1, r, cleared s.mem 0x5600 24⟩ (calls + 1) fuel
    let some t := step s | throw s!"Unsupported stack copy instruction at {s.pc}."
    if t.pc == coreRV64EvalScriptBase + 1376 then
      unless calls == afterMove + (if append.isSome then 1 else 0) &&
          readLE s.mem s.pc 2 == 0x8082 do
        throw "Unexpected helper return or count of runtime calls."
      return t
    copyStepsAt append n t calls fuel

private def copySteps := copyStepsAt none

-- The interpreter releases only its temporary reader buffer. Overwrite
-- it on return so any alias with the stack payload becomes observable.
private def releaseReader (ptr : Word) (n : Nat) (link sp previous : Word)
    (released : Bool) (s : State) : Nat → Except String State
  | 0 => .error "Interpreter release fuel."
  | fuel + 1 => do
    let r := s.regs
    if s.pc == coreRV64SizedDeleteBase then
      unless !released && r 1 == coreRV64EvalScriptBase + 606 && r 2 == sp &&
          r 10 == ptr && r 11 == BitVec.ofNat 64 n do
        throw "Unexpected interpreter delete."
      deleteCodeRV s
      -- The delete call can spill its own link where the last helper saved its link.
      unless readLE s.mem (sp - 8) 8 == previous do
        throw s!"Unexpected saved helper link {readLE s.mem (sp - 8) 8}, expected {previous}."
      let spilled := store64 s.mem (sp - 8) (r 1)
      let out := cleared spilled (r 10) n
      let volatile := [1, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31]
      let resume := fun j => if volatile.contains j then 0xdead else r j
      return ← releaseReader ptr n link sp previous true ⟨r 1, resume, out⟩ fuel
    let some t := step s | throw s!"Unsupported interpreter cleanup instruction at {s.pc}."
    if t.pc == link then
      unless released && readLE s.mem s.pc 2 == 0x8082 do
        throw "Missing reader release or unexpected interpreter return."
      return t
    releaseReader ptr n link sp previous released t fuel

private def releaseSteps := releaseReader 0x5000

-- Growing the reader vector allocates before releasing the old buffer.
-- The response may clobber all caller-saved registers and freed bytes.
private def growReplay (old len sp : Word) (run : RV64.Replay) (calls : Nat) :
    Nat → Except String State
  | 0 => .error "Growing reader exhausted fuel."
  | fuel + 1 => do
    let s := run.state
    let r := s.regs
    if s.pc == coreRV64OperatorNewBase then
      unless calls == 0 && r 1 == coreRV64GetOpBase + 318 && r 2 == sp - 112 &&
          r 10 == len && old.toNat < len.toNat do
        throw "Unexpected replacement allocation."
      let t ← runNew s 0x9000 s 16
      return ← growReplay old len sp (.start t) 1 fuel
    if s.pc == coreRV64SizedDeleteBase then
      unless calls == 1 && r 1 == coreRV64GetOpBase + 370 && r 2 == sp - 112 &&
          r 10 == 0x5000 && r 11 == old do
        throw "Unexpected release of the previous reader buffer."
      deleteCodeRV s
      let out := cleared s.mem (r 10) old.toNat
      let volatile := [1, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31]
      let resume := fun j => if volatile.contains j then 0xdead else r j
      return ← growReplay old len sp (.start ⟨r 1, resume, out⟩) 2 fuel
    let some t := run.next | throw s!"Unsupported reader growth instruction at {s.pc}."
    if t.pc == coreRV64EvalScriptBase + 400 then
      unless calls == 2 && readLE s.mem s.pc 2 == 0x8082 do
        throw "Missing allocation, release or reader return."
      return t.state
    growReplay old len sp t calls fuel

private def growSteps (old len sp : Word) (s : State) :=
  growReplay old len sp (.start s)

-- With a suffix the copy must stop at its first byte. With no suffix,
-- check the final interpreter return with and without a status pointer.
private def checkPayload (encoding : List UInt8) (n : Nat) (indirect : Bool)
    (last : Bool := false) (err : Word := 0x4000)
    (suffix : List UInt8 := [78]) (expected : Option (List UInt8) := none) : IO Unit := do
  let (_, m, _, _, _, _) := rvFixture (some 1) false indirect 0 0 err
  let bytes := (List.range n).map fun i => UInt8.ofNat (17 * i + 151)
  let script := encoding ++ bytes ++ if last then [] else suffix
  let start : Word := if indirect then 0x3400 else 0x3000
  let m := overlay m coreRV64MemmovePLTBase coreRV64MemmovePLT
  let m := store64 m coreRV64MemmoveSlot 0x5300
  let data := overlay m start (script.map UInt8.toBitVec).toArray
  let mem := storeLE 4 data 0x301c (BitVec.ofNat 64 (script.length + if indirect then 29 else 0))
  let r : Nat → Word := fun i => match i with
    | 1 => 0x6200
    | 2 => 0x8000 - 720
    | 10 => 0x6000
    | 11 => 0x3000
    | 12 | 14 => 0
    | 13 => 0x4800
    | 15 => 0x4200
    | 16 => err
    | _ => BitVec.ofNat 64 (0x9010 + i)
  let len := BitVec.ofNat 64 n
  let t ← IO.ofExcept (readerSteps coreRV64StackCopyBase len false
    ⟨coreRV64EvalScriptBase, r, mem⟩ (600 + n * 24))
  let sp := r 2 - 1744
  let vec := sp + 312
  unless t.regs 1 == coreRV64EvalScriptBase + 1376 && t.regs 2 == sp &&
      t.regs 10 == r 10 && t.regs 11 == 0 && t.regs 12 == vec &&
      readLE t.mem vec 8 == 0x5000 && readLE t.mem (vec + 8) 8 == 0x5000 + len &&
      readLE t.mem (vec + 16) 8 == 0x5000 + len &&
      readLE t.mem (sp + 208) 8 == start + BitVec.ofNat 64 (encoding.length + n) &&
      t.regs 27 == start + BitVec.ofNat 64 script.length &&
      [0, 8, 16].all (fun i => readLE t.mem (r 10 + i) 8 == 0) do
    throw (IO.userError s!"Unexpected stack copy arguments on {encoding}, {n}, {indirect}.")
  for byte in bytes, i in [:n] do
    unless t.mem (0x5000 + BitVec.ofNat 64 i) == byte.toBitVec do
      throw (IO.userError s!"Incorrect byte {i} of the {n}-byte stack copy source.")
  let done ← IO.ofExcept (copySteps n t 0 240)
  unless [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27].all
      (fun i => done.regs i == t.regs i) &&
      readLE done.mem (r 10) 8 == 0x5600 && readLE done.mem (r 10 + 8) 8 == 0x5618 &&
      readLE done.mem (r 10 + 16) 8 == 0x5618 && readLE done.mem 0x5600 8 == 0x5800 &&
      readLE done.mem 0x5608 8 == 0x5800 + len && readLE done.mem 0x5610 8 == 0x5800 + len &&
      [0, 8, 16].all (fun i => readLE done.mem (vec + i) 8 == readLE t.mem (vec + i) 8) do
    throw (IO.userError s!"Unexpected stack or frame after the {n}-byte copy.")
  for byte in bytes, i in [:n] do
    let off := BitVec.ofNat 64 i
    unless done.mem (0x5000 + off) == byte.toBitVec && done.mem (0x5800 + off) == byte.toBitVec do
      throw (IO.userError s!"Incorrect source or destination byte {i} after the {n}-byte copy.")
  if last then
    let out ← IO.ofExcept (releaseSteps n (r 1) sp
      (coreRV64EvalScriptBase + 1376) false done 160)
    unless out.regs 10 == 1 && (err == 0 || readLE out.mem err 4 == 0) &&
        readLE out.mem (sp - 8) 8 == coreRV64EvalScriptBase + 606 &&
        [1, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27].all
          (fun j => out.regs j == r j) &&
        [0, 8, 16].all (fun i => readLE out.mem (r 10 + i) 8 == readLE done.mem (r 10 + i) 8 &&
          readLE out.mem (0x5600 + i) 8 == readLE done.mem (0x5600 + i) 8) do
      throw (IO.userError s!"Incorrect interpreter return after copying {n} bytes.")
    for byte in bytes, i in [:n] do
      let off := BitVec.ofNat 64 i
      unless out.mem (0x5000 + off) == 0xa5 && out.mem (0x5800 + off) == byte.toBitVec do
        throw (IO.userError s!"Incorrect freed or retained byte {i} on interpreter return.")
  else
    let next ← IO.ofExcept (readerSteps coreRV64GetOpBase len true done 96)
    let cursor := start + BitVec.ofNat 64 (encoding.length + n)
    let stop := cursor + BitVec.ofNat 64 suffix.length
    let some op := suffix.head? | throw (IO.userError "Missing second opcode.")
    unless next.regs 1 == coreRV64EvalScriptBase + 400 && next.regs 2 == sp &&
        next.regs 9 == r 10 && next.regs 10 == sp + 208 && next.regs 11 == stop &&
        next.regs 12 == sp + 204 && next.regs 13 == vec && next.regs 18 == r 11 &&
        next.regs 19 == err && next.regs 22 == 0 && next.regs 23 == 1 && next.regs 24 == -1 &&
        next.regs 27 == stop && readLE next.mem (sp + 72) 8 == 0 &&
        readLE next.mem (sp + 96) 8 == 0 && readLE next.mem (sp + 208) 8 == cursor &&
        next.mem cursor == op.toBitVec && [0, 8, 16].all (fun i =>
          readLE next.mem (vec + i) 8 == readLE done.mem (vec + i) 8 &&
          readLE next.mem (r 10 + i) 8 == readLE done.mem (r 10 + i) 8 &&
          readLE next.mem (0x5600 + i) 8 == readLE done.mem (0x5600 + i) 8) do
      throw (IO.userError s!"Incorrect second reader arguments after {encoding}, {n}, {indirect}.")
    for byte in bytes, i in [:n] do
      let off := BitVec.ofNat 64 i
      unless next.mem (0x5000 + off) == byte.toBitVec && next.mem (0x5800 + off) == byte.toBitVec do
        throw (IO.userError s!"Lost source or destination byte {i} at second reader entry.")
    let payload := expected.getD []
    let size := BitVec.ofNat 64 payload.length
    let growth := decide (n < payload.length)
    let dst : Word := if growth then 0x9000 else 0x5000
    let fuel := 350 + 24 * suffix.length
    let second ← IO.ofExcept (if growth then growSteps len size sp next 0 fuel
      else readerSteps (coreRV64EvalScriptBase + 400) len true next fuel)
    let opcode : Word := if expected.isSome then BitVec.ofNat 64 op.toNat else 0xff
    unless second.regs 10 == (if expected.isSome then 1 else 0) &&
        readLE second.mem (sp + 204) 4 == opcode && readLE second.mem (sp + 208) 8 == stop &&
        readLE second.mem vec 8 == dst &&
        readLE second.mem (vec + 8) 8 == dst + size &&
        readLE second.mem (vec + 16) 8 == dst + (if growth then size else len) &&
        [1, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27].all
          (fun i => second.regs i == next.regs i) &&
        [0, 8, 16].all (fun i =>
          readLE second.mem (r 10 + i) 8 == readLE done.mem (r 10 + i) 8 &&
          readLE second.mem (0x5600 + i) 8 == readLE done.mem (0x5600 + i) 8) do
      throw (IO.userError s!"Incorrect second reader return for {encoding}, {n}, {op}.")
    for byte in payload, i in [:payload.length] do
      unless second.mem (dst + BitVec.ofNat 64 i) == byte.toBitVec do
        throw (IO.userError s!"Incorrect byte {i} in the second reader vector.")
    for byte in bytes, i in [:n] do
      unless second.mem (0x5800 + BitVec.ofNat 64 i) == byte.toBitVec &&
          (!growth || second.mem (0x5000 + BitVec.ofNat 64 i) == 0xa5) do
        throw (IO.userError s!"First stack item changed at byte {i} on the second read.")

-- Execute the outer verifier on the same stack through the truth scan
-- and both final releases. The payload can have the same size as its header.
private def checkSpend (encoding bytes : List UInt8) (truth : Bool)
    (flags witness err : Word) : IO Unit := do
  let script := encoding ++ bytes
  let indirect := decide (script.length > 28)
  let (r, mem, fills, _, _, _) := rvFixture (some 1) false indirect flags witness err
  let start : Word := if indirect then 0x3400 else 0x3000
  let m := overlay mem coreRV64MemmovePLTBase coreRV64MemmovePLT
  let m := store64 m coreRV64MemmoveSlot 0x5300
  let data := overlay m start (script.map UInt8.toBitVec).toArray
  let m := storeLE 4 data 0x301c (BitVec.ofNat 64 (script.length + if indirect then 29 else 0))
  let r := fun i => if i == 1 then 0x6200 else r i
  let n := bytes.length
  let size := BitVec.ofNat 64 n
  let (entry, calls) ← IO.ofExcept
    (runRVTo coreRV64EvalScriptBase true false ⟨coreRV64VerifyScriptBase, r, m⟩ 0 fills 700)
  let invoke ← IO.ofExcept (readerSteps coreRV64StackCopyBase size false entry (600 + 24 * n))
  let copied ← IO.ofExcept (copySteps n invoke 0 240)
  let sp := r 2 - 720 - 1744
  let done ← IO.ofExcept (releaseSteps n (entry.regs 1) sp
    (coreRV64EvalScriptBase + 1376) false copied 160)
  for byte in bytes, i in [:n] do
    let off := BitVec.ofNat 64 i
    unless done.mem (0x5800 + off) == byte.toBitVec && done.mem (0x5000 + off) == 0xa5 do
      throw (IO.userError s!"Incorrect interpreter payload at byte {i}.")
  let requests : List Request :=
    [.free 0x5800 size (some (BitVec.ofNat 64 (bytes.headD 0).toNat)), .free 0x5600 24 none]
  let (out, visits) ← IO.ofExcept (runRVTo (r 1) true false done calls requests (800 + 16 * n))
  let unexpected := witness == 0x4500 && (flags &&& 0x800) != 0
  let status : Word := if !truth then 2 else if unexpected then 42 else 0
  unless visits == 2 && done.regs 10 == 1 && out.regs 10 == (if status == 0 then 1 else 0) &&
      readLE out.mem 0x4000 4 == (if err == 0 then 0xffffffff else status) &&
      [1, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27].all
        (fun j => out.regs j == r j) do
    throw (IO.userError s!"Unexpected spend return for {encoding}, {n}, {flags}, {witness}.")

-- Run the linked jump through the resolved slot before answering memmove.
-- The one-byte branch copies in the linked code and has no library call.
private def transferX (s : X86.State) (source dest : Word) (n : Nat) : Except String X86.State := do
  let some t := X86.step s | throw "Unsupported x86-64 memmove stub."
  unless s.pc == coreAMD64MemmovePLTBase && t.pc == 0x5300 && t.regs 4 == 0x27548 &&
      readLE t.mem 0x27548 8 == coreAMD64StackCopyBase + 272 && t.regs 7 == dest &&
      t.regs 6 == source && t.regs 2 == BitVec.ofNat 64 n do
    throw "Unexpected x86-64 memmove arguments or link."
  let moved : Memory := fun a =>
    let off := a - t.regs 7
    if off.toNat < n then t.mem (t.regs 6 + off) else t.mem a
  return resumeX { t with mem := moved } (t.regs 7)

private def moveX (s : X86.State) (n calls : Nat) : Except String (X86.State × Nat) := do
  if n == 1 then return (s, calls)
  let back ← transferX s 0x4900 0x5800 n
  runXTo coreAMD64SizedDeleteBase back calls [] 160

-- Three allocations create the reader buffer, element header and payload.
-- Poison the released reader to expose any use of it by the final truth test.
private def checkSpendX (encoding bytes : List UInt8) (truth : Bool)
    (flags witness err : Word) : IO Unit := do
  let script := encoding ++ bytes
  let indirect := decide (script.length > 28)
  let (r, mem, _, _, _) := xFixture (some 1) false indirect flags witness err
  let start : Word := if indirect then 0x3400 else 0x3000
  let m := overlay mem coreAMD64MemmovePLTBase coreAMD64MemmovePLT
  let m := store64 m coreAMD64MemmoveSlot 0x5300
  let data := overlay m start (script.map UInt8.toBitVec).toArray
  let m := storeLE 4 data 0x301c (BitVec.ofNat 64 (script.length + if indirect then 29 else 0))
  let n := bytes.length
  let size := BitVec.ofNat 64 n
  let requests := [Request.alloc size 0x4900 (coreAMD64GetOpBase + 409),
    .alloc 24 0x5600 (coreAMD64StackCopyBase + 540),
    .alloc size 0x5800 (coreAMD64StackCopyBase + 206)]
  let target := if n == 1 then coreAMD64SizedDeleteBase else coreAMD64MemmovePLTBase
  let (before, calls) ← IO.ofExcept (runXTo target
    ⟨coreAMD64VerifyScriptBase, r, .unknown, m, 0x6000⟩ 0 requests (1600 + 32 * n))
  unless calls == 2 do throw (IO.userError "Missing x86-64 EvalScript call.")
  let (release, visits) ← IO.ofExcept (moveX before n calls)
  IO.ofExcept (deleteX release 0x4900 size 0x275b8 (coreAMD64EvalScriptBase + 1438))
  let same (a ptr len : Word) := readLE release.mem a 8 == ptr &&
    readLE release.mem (a + 8) 8 == ptr + len && readLE release.mem (a + 16) 8 == ptr + len
  unless same 0x27d80 0x5600 24 && same 0x5600 0x5800 size && same 0x276e0 0x4900 size do
    throw (IO.userError "Incorrect x86-64 reader, stack or item header.")
  for byte in bytes, i in [:n] do
    let off := BitVec.ofNat 64 i
    unless release.mem (0x5800 + off) == byte.toBitVec &&
        release.mem (0x4900 + off) == byte.toBitVec do
      throw (IO.userError s!"Incorrect x86-64 payload at byte {i}.")
  let out := cleared release.mem 0x4900 n
  let back := resumeX { release with mem := out } 0
  let (done, visits) ← IO.ofExcept (runXTo (coreAMD64VerifyScriptBase + 523) back visits [] 120)
  let drops : List Request :=
    [.free 0x5800 size (some (BitVec.ofNat 64 (bytes.headD 0).toNat)), .free 0x5600 24 none]
  let (last, total) ← IO.ofExcept (runXTo 0x5000 done visits drops (1000 + 20 * n))
  let unexpected := witness == 0x4500 && (flags &&& 0x800) != 0
  let status : Word := if !truth then 2 else if unexpected then 42 else 0
  unless total == 2 && done.regs 0 == 1 && last.regs 0 == (if status == 0 then 1 else 0) &&
      readLE last.mem 0x4000 4 == (if err == 0 then 0xffffffff else status) &&
      last.regs 4 == 0x28010 && last.fsBase == 0x6000 &&
      [3, 5, 12, 13, 14, 15].all (fun i => last.regs i == r i) do
    throw (IO.userError s!"Unexpected x86-64 return for {encoding}, {n}, {flags}, {witness}.")

-- Each allocation has its own interval, even when two requests have equal sizes.
-- The first payload starts at 0x5800 and the second at 0x9600. The two headers
-- occupy the array at 0x9400 once the first header moves there from 0x5600.
private def pairScript (m : Memory) (script : List UInt8) : Memory × Word :=
  let indirect := decide (28 < script.length)
  let start : Word := if indirect then 0x3400 else 0x3000
  let data := overlay m start (script.map UInt8.toBitVec).toArray
  (storeLE 4 data 0x301c (BitVec.ofNat 64 (script.length + if indirect then 29 else 0)),
    start + BitVec.ofNat 64 script.length)

private def headerAt (m : Memory) (a ptr : Word) (len cap : Nat) : Bool :=
  readLE m a 8 == ptr && readLE m (a + 8) 8 == ptr + BitVec.ofNat 64 len &&
    readLE m (a + 16) 8 == ptr + BitVec.ofNat 64 cap

private def bytesAt (m : Memory) (ptr : Word) (bytes : List UInt8) : Bool :=
  bytes.zipIdx.all fun (byte, i) => m (ptr + BitVec.ofNat 64 i) == byte.toBitVec

-- At the second insertion the first header is still live. A growing reader
-- has already released its old storage, while a shorter read keeps it.
private def secondSource (m : Memory) (stack vec old dest : Word)
    (bytes payload : List UInt8) : Bool :=
  headerAt m stack 0x5600 24 24 && headerAt m 0x5600 0x5800 bytes.length bytes.length &&
    bytesAt m 0x5800 bytes &&
    headerAt m vec dest payload.length (max bytes.length payload.length) &&
    bytesAt m dest payload && (old == dest || bytesAt m old (List.replicate bytes.length 0xa5))

-- EvalScript reports success before VerifyScript reads the top item.
-- It must preserve both payloads and free the reader at its capacity.
private def pairReturned (m : Memory) (stack dest err : Word) (bytes payload : List UInt8) : Bool :=
  headerAt m stack 0x9400 48 48 && headerAt m 0x9400 0x5800 bytes.length bytes.length &&
    headerAt m 0x9418 0x9600 payload.length payload.length &&
    bytesAt m 0x5800 bytes && bytesAt m 0x9600 payload &&
    bytesAt m 0x5600 (List.replicate 24 0xa5) &&
    bytesAt m dest (List.replicate (max bytes.length payload.length) 0xa5) &&
    readLE m 0x4000 4 == (if err == 0 then 0xffffffff else 0)

private def pairDrops (bytes payload : List UInt8) : List Request :=
  [.free 0x5800 (BitVec.ofNat 64 bytes.length) (some (BitVec.ofNat 64 (bytes.headD 0).toNat)),
   .free 0x9600 (BitVec.ofNat 64 payload.length) (some (BitVec.ofNat 64 (payload.headD 0).toNat)),
   .free 0x9400 48 none]

private def pairStatus (truth : Bool) (flags witness : Word) : Word :=
  if !truth then 2 else if witness == 0x4500 && (flags &&& 0x800) != 0 then 42 else 0

-- Check both insertion returns, the cursor after reading the second
-- push, the reader release, and the verifier's three sized deletes.
private def checkPairRV (script bytes payload : List UInt8) (truth : Bool)
    (flags witness err : Word) : IO Unit := do
  let (regs, mem, fills, _, _, _) :=
    rvFixture (some 1) false (decide (28 < script.length)) flags witness err
  let r := fun i => if i == 1 then 0x6200 else regs i
  let m := overlay mem coreRV64MemmovePLTBase coreRV64MemmovePLT
  let (m, stop) := pairScript (store64 m coreRV64MemmoveSlot 0x5300) script
  let n := bytes.length
  let k := payload.length
  let len := BitVec.ofNat 64 n
  let size := BitVec.ofNat 64 k
  let dest : Word := if n < k then 0x9000 else 0x5000
  let sp := r 2 - 720 - 1744
  let stack := r 2 - 720 + 56
  let (entry, calls) ← IO.ofExcept
    (runRVTo coreRV64EvalScriptBase true false ⟨coreRV64VerifyScriptBase, r, m⟩ 0 fills 700)
  let first ← IO.ofExcept (readerSteps coreRV64StackCopyBase len false entry (600 + 24 * n))
  let copied ← IO.ofExcept (copySteps n first 0 240)
  let next ← IO.ofExcept (readerSteps coreRV64GetOpBase len true copied 96)
  let fuel := 350 + 24 * k
  let result ← IO.ofExcept (if n < k then growSteps len size sp next 0 fuel
    else readerSteps (coreRV64EvalScriptBase + 400) len true next fuel)
  let second ← IO.ofExcept (readerSteps coreRV64StackCopyBase size true result 160)
  unless second.regs 1 == coreRV64EvalScriptBase + 1376 && second.regs 2 == sp &&
      second.regs 10 == stack && second.regs 11 == 0x5618 && second.regs 12 == sp + 312 &&
      readLE second.mem (sp + 208) 8 == stop && second.regs 27 == stop &&
      secondSource second.mem stack (sp + 312) 0x5000 dest bytes payload do
    throw (IO.userError s!"Unexpected RV64 second stack copy for lengths {n}, {k}.")
  let pair ← IO.ofExcept (copyStepsAt (some dest) k second 0 280)
  let done ← IO.ofExcept (releaseReader dest (max n k) (entry.regs 1) sp
    (coreRV64EvalScriptBase + 1376) false pair 160)
  unless done.regs 10 == 1 && pairReturned done.mem stack dest err bytes payload do
    throw (IO.userError s!"Incorrect RV64 pair on interpreter return for lengths {n}, {k}.")
  let (out, visits) ← IO.ofExcept
    (runRVTo (r 1) true false done calls (pairDrops bytes payload) (900 + 16 * k))
  let status := pairStatus truth flags witness
  unless visits == 2 && out.regs 10 == (if status == 0 then 1 else 0) &&
      readLE out.mem 0x4000 4 == (if err == 0 then 0xffffffff else status) &&
      [1, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27].all
        (fun j => out.regs j == r j) do
    throw (IO.userError s!"Unexpected RV64 pair return for {n}, {k}, {flags}, {witness}.")

-- Reach the real reader and stack releases at their linked calls and
-- overwrite exactly the bytes retired by each sized delete.
private def checkPairX (script bytes payload : List UInt8) (truth : Bool)
    (flags witness err : Word) : IO Unit := do
  let (r, mem, _, _, _) :=
    xFixture (some 1) false (decide (28 < script.length)) flags witness err
  let m := overlay mem coreAMD64MemmovePLTBase coreAMD64MemmovePLT
  let (m, stop) := pairScript (store64 m coreAMD64MemmoveSlot 0x5300) script
  let n := bytes.length
  let k := payload.length
  let len := BitVec.ofNat 64 n
  let size := BitVec.ofNat 64 k
  let dest : Word := if n < k then 0x9000 else 0x4900
  let first := [Request.alloc len 0x4900 (coreAMD64GetOpBase + 409),
    .alloc 24 0x5600 (coreAMD64StackCopyBase + 540),
    .alloc len 0x5800 (coreAMD64StackCopyBase + 206)]
  let target := if n == 1 then coreAMD64EvalScriptBase + 2111 else coreAMD64MemmovePLTBase
  let (before, calls) ← IO.ofExcept (runXTo target
    ⟨coreAMD64VerifyScriptBase, r, .unknown, m, 0x6000⟩ 0 first (1600 + 32 * n))
  let copied ← if n == 1 then pure before else IO.ofExcept (transferX before 0x4900 0x5800 n)
  let (ready, visits) ← if n < k then do
      let more := [Request.alloc size dest (coreAMD64GetOpBase + 409)]
      let (release, count) ← IO.ofExcept
        (runXTo coreAMD64SizedDeleteBase copied calls more (500 + 32 * k))
      IO.ofExcept (deleteX release 0x4900 len 0x27558 (coreAMD64GetOpBase + 479))
      pure (resumeX { release with mem := cleared release.mem 0x4900 n } 0, count)
    else pure (copied, calls)
  let (next, count) ← IO.ofExcept
    (runXTo coreAMD64StackCopyBase ready visits [] (500 + 32 * k))
  unless next.regs 4 == 0x275b8 && readLE next.mem 0x275b8 8 == coreAMD64EvalScriptBase + 2111 &&
      next.regs 7 == 0x27d80 && next.regs 6 == 0x5618 && next.regs 2 == 0x276e0 &&
      readLE next.mem 0x27678 8 == stop &&
      secondSource next.mem 0x27d80 0x276e0 0x4900 dest bytes payload do
    throw (IO.userError s!"Unexpected x86-64 second stack copy for lengths {n}, {k}.")
  let second := [Request.alloc 48 0x9400 (coreAMD64StackCopyBase + 540),
    .alloc size 0x9600 (coreAMD64StackCopyBase + 206)]
  let target := if k == 1 then coreAMD64SizedDeleteBase else coreAMD64MemmovePLTBase
  let (move, count) ← IO.ofExcept (runXTo target next count second 240)
  let (old, count) ← if k == 1 then pure (move, count) else do
    let back ← IO.ofExcept (transferX move dest 0x9600 k)
    IO.ofExcept (runXTo coreAMD64SizedDeleteBase back count [] 180)
  IO.ofExcept (deleteX old 0x5600 24 0x27548 (coreAMD64StackCopyBase + 433))
  let installed := resumeX { old with mem := cleared old.mem 0x5600 24 } 0
  let (release, count) ← IO.ofExcept (runXTo coreAMD64SizedDeleteBase installed count [] 220)
  IO.ofExcept (deleteX release dest (BitVec.ofNat 64 (max n k)) 0x275b8
    (coreAMD64EvalScriptBase + 1438))
  let back := resumeX { release with mem := cleared release.mem dest (max n k) } 0
  let (done, count) ← IO.ofExcept (runXTo (coreAMD64VerifyScriptBase + 523) back count [] 120)
  unless done.regs 0 == 1 && pairReturned done.mem 0x27d80 dest err bytes payload do
    throw (IO.userError s!"Incorrect x86-64 pair on interpreter return for lengths {n}, {k}.")
  let (out, total) ← IO.ofExcept
    (runXTo 0x5000 done count (pairDrops bytes payload) (1000 + 20 * k))
  let status := pairStatus truth flags witness
  unless total == 2 && out.regs 0 == (if status == 0 then 1 else 0) &&
      readLE out.mem 0x4000 4 == (if err == 0 then 0xffffffff else status) &&
      out.regs 4 == 0x28010 && out.fsBase == 0x6000 &&
      [3, 5, 12, 13, 14, 15].all (fun i => out.regs i == r i) do
    throw (IO.userError s!"Unexpected x86-64 pair return for {n}, {k}, {flags}, {witness}.")

-- The third insertion grows the header array to four slots.
-- The fourth fills the spare slot without moving that array.
-- The array and aligned payloads fit both fixtures' writable heap intervals.
private def checkStack (four : Bool) (last : UInt8) (flags witness status : Word) :
    IO Unit := do
  let values : List UInt8 := if four then [1, 0, 2, last] else [1, 0, last]
  let script := values.flatMap fun byte => [1, byte]
  let array : Word := 0x9500
  let payload := fun (i : Nat) => (0x9600 : Word) + BitVec.ofNat 64 (16 * i)
  let occupied := BitVec.ofNat 64 (24 * values.length)
  let drops := values.zipIdx.map fun (byte, i) =>
    Request.free (payload i) 1 (some (BitVec.ofNat 64 byte.toNat))
  let drops := drops ++ [.free array 96 none]
  let expected : Word := if status == 0 then 1 else 0
  let intact := fun (m : Memory) (stack reader : Word) =>
    headerAt m stack array occupied.toNat 96 &&
      bytesAt m reader [0xa5] && bytesAt m 0x9400 (List.replicate 48 0xa5) &&
      bytesAt m 0x5600 (List.replicate 24 0xa5) &&
      values.zipIdx.all fun (byte, i) =>
        let ptr := payload i
        headerAt m (array + BitVec.ofNat 64 (24 * i)) ptr 1 1 && bytesAt m ptr [byte]
  let (regs, mem, fills, _, _, _) := rvFixture (some 1) false false flags witness 0x4000
  let r := fun i => if i == 1 then 0x6200 else regs i
  let (m, _) := pairScript mem script
  let sp := r 2 - 720 - 1744
  let alloc := coreRV64StackCopyBase + 446
  let copy := coreRV64StackCopyBase + 152
  let release := coreRV64StackCopyBase + 356
  let heap : List Request := [.alloc 1 0x5000 (coreRV64GetOpBase + 318),
    .alloc 24 0x5600 alloc, .alloc 1 (payload 0) copy,
    .alloc 48 0x9400 alloc, .alloc 1 (payload 1) copy, .retire 0x5600 24 (sp - 112) release,
    .alloc 96 array alloc, .alloc 1 (payload 2) copy, .retire 0x9400 48 (sp - 112) release]
  let heap := if four then heap ++ [.alloc 1 (payload 3) (coreRV64EvalScriptBase + 1214)] else heap
  let heap := heap ++ [.retire 0x5000 1 sp (coreRV64EvalScriptBase + 606)]
  let (done, calls) ← IO.ofExcept (runRVTo (coreRV64VerifyScriptBase + 328) true false
    ⟨coreRV64VerifyScriptBase, r, m⟩ 0 (fills ++ heap) 4000)
  unless done.regs 10 == 1 && intact done.mem (r 2 - 720 + 56) 0x5000 do
    throw (IO.userError s!"RV64 stack mismatch after {values}.")
  let (out, count) ← IO.ofExcept (runRVTo (r 1) true false done calls drops 1200)
  unless count == 2 && out.regs 10 == expected && readLE out.mem 0x4000 4 == status &&
      [1, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27].all
        (fun j => out.regs j == r j) do
    throw (IO.userError s!"RV64 stack verdict mismatch after {values}.")
  let (r, mem, _, _, _) := xFixture (some 1) false false flags witness 0x4000
  let (m, _) := pairScript mem script
  let alloc := coreAMD64StackCopyBase + 540
  let copy := coreAMD64StackCopyBase + 206
  let release := coreAMD64StackCopyBase + 433
  let heap : List Request := [.alloc 1 0x4900 (coreAMD64GetOpBase + 409),
    .alloc 24 0x5600 alloc, .alloc 1 (payload 0) copy,
    .alloc 48 0x9400 alloc, .alloc 1 (payload 1) copy, .retire 0x5600 24 0x27548 release,
    .alloc 96 array alloc, .alloc 1 (payload 2) copy, .retire 0x9400 48 0x27548 release]
  let heap := if four then heap ++ [.alloc 1 (payload 3) (coreAMD64EvalScriptBase + 1824)] else heap
  let heap := heap ++ [.retire 0x4900 1 0x275b8 (coreAMD64EvalScriptBase + 1438)]
  let (done, calls) ← IO.ofExcept (runXTo (coreAMD64VerifyScriptBase + 523)
    ⟨coreAMD64VerifyScriptBase, r, .unknown, m, 0x6000⟩ 0 heap 4000)
  unless done.regs 0 == 1 && intact done.mem 0x27d80 0x4900 do
    throw (IO.userError s!"x86-64 stack mismatch after {values}.")
  let (out, count) ← IO.ofExcept (runXTo 0x5000 done calls drops 1200)
  unless count == 2 && out.regs 0 == expected && readLE out.mem 0x4000 4 == status &&
      out.regs 4 == 0x28010 && out.fsBase == 0x6000 &&
      [3, 5, 12, 13, 14, 15].all (fun i => out.regs i == r i) do
    throw (IO.userError s!"x86-64 stack verdict mismatch after {values}.")

-- An oversized first push releases the reader buffer without creating a stack element.
private def checkOversize (encoding suffix : List UInt8) (n : Nat) (err : Word) : IO Unit := do
  let script := encoding ++ List.replicate n 0x51 ++ suffix
  let (r, m, fills, _, _, _) := rvFixture (some 1) false true 0x20e15 0x4500 err
  let m := overlay m 0x3400 (script.map UInt8.toBitVec).toArray
  let m := storeLE 4 m 0x301c (BitVec.ofNat 64 (script.length + 29))
  let r := fun i => if i == 1 then 0x6200 else r i
  let (entry, calls) ← IO.ofExcept
    (runRVTo coreRV64EvalScriptBase true false ⟨coreRV64VerifyScriptBase, r, m⟩ 0 fills 700)
  let read ← IO.ofExcept (readerSteps (coreRV64EvalScriptBase + 400)
    (BitVec.ofNat 64 n) false entry (600 + 24 * n))
  let sp := r 2 - 720 - 1744
  unless read.regs 10 == 1 && readLE read.mem (sp + 312) 8 == 0x5000 &&
      readLE read.mem (sp + 320) 8 == 0x5000 + BitVec.ofNat 64 n &&
      readLE read.mem (sp + 208) 8 == 0x3400 + BitVec.ofNat 64 (encoding.length + n) do
    throw (IO.userError "Incorrect reader vector or cursor on an oversized push.")
  let done ← IO.ofExcept (releaseSteps n (entry.regs 1) sp
    (coreRV64EvalScriptBase + 400) false read 160)
  let (out, visits) ← IO.ofExcept (runRVTo (r 1) true false done calls [] 300)
  unless visits == 2 && done.regs 10 == 0 && out.regs 10 == 0 &&
      readLE out.mem 0x4000 4 == (if err == 0 then 0xffffffff else 5) &&
      [1, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27].all
        (fun j => out.regs j == r j) do
    throw (IO.userError s!"Unexpected oversize return for {encoding}, {n}, {err}.")

-- Run the linked predicate and operator new with only malloc supplied.
private def witnessSteps (n : Nat) (allocated : Bool) (s : State) :
    Nat → Except String (State × Bool)
  | 0 => .error "Witness predicate exhausted its step budget."
  | fuel + 1 => do
    if s.pc == 0x5000 then return (s, allocated)
    if s.pc == coreRV64OperatorNewBase then
      unless !allocated && s.regs 10 == BitVec.ofNat 64 n &&
          s.regs 1 == coreRV64IsWitnessProgramBase + 248 && s.regs 2 == 0x8000 - 96 do
        throw "Incorrect witness allocation."
      return ← witnessSteps n true (← runNew s 0x5500 s 16) fuel
    let some t := step s | throw s!"Unsupported witness instruction at {s.pc}."
    witnessSteps n allocated t fuel

private def checkProgram (version n : Nat) (indirect : Bool)
    (mismatch : Bool := false) : IO Unit := do
  let (regs, mem, _, _, _, _) := rvFixture (some 1) false indirect 0 0 0x4000
  let r := fun i => if i == 10 then 0x3000 else if i == 11 then 0x4000
    else if i == 12 then 0x4800 else regs i
  let start : Word := if indirect then 0x3400 else 0x3000
  let byte := fun i : Nat => BitVec.ofNat 8 (253 + i * 17)
  let data : Memory := fun a =>
    let i := (a - start).toNat
    if i == 0 then BitVec.ofNat 8 (if version == 0 then 0 else 80 + version)
    else if i == 1 then BitVec.ofNat 8 (if mismatch then n - 1 else n)
    else if i < n + 2 then byte (i - 2)
    else mem a
  let m := storeLE 4 data 0x301c (BitVec.ofNat 64 (n + 2 + if indirect then 29 else 0))
  let (out, alloc) ← IO.ofExcept
    (witnessSteps n false ⟨coreRV64IsWitnessProgramBase, r, m⟩ 420)
  let ok := !mismatch && decide (2 ≤ n ∧ n ≤ 40 ∧ version ≤ 16)
  unless alloc == ok && out.regs 10 == (if ok then 1 else 0) &&
      [1, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27].all
        (fun i => out.regs i == r i) do
    throw (IO.userError s!"Unexpected witness return for {version}, {n}, {indirect}.")
  let finish := 0x5500 + BitVec.ofNat 64 n
  unless readLE out.mem 0x4000 4 == (if ok then BitVec.ofNat 64 version else 0xffffffff) &&
      readLE out.mem 0x4800 8 == (if ok then 0x5500 else 0) &&
      readLE out.mem 0x4808 8 == (if ok then finish else 0) &&
      readLE out.mem 0x4810 8 == (if ok then finish else 0) do
    throw (IO.userError "Incorrect witness version or vector header.")
  for i in [:n] do
    unless out.mem (start + 2 + BitVec.ofNat 64 i) == byte i &&
        (!ok || out.mem (0x5500 + BitVec.ofNat 64 i) == byte i) do
      throw (IO.userError s!"Incorrect witness program byte at index {i}.")

private def checkDispatch (bias : Word) (i : Nat) : IO Unit := do
  let base := bias + coreRV64EvalScriptBase
  let table := bias + coreRV64EvalDispatchBase
  let code := overlay (fun _ => 0) base coreRV64EvalScript
  let m := if i ≤ 107 then overlay code table coreRV64EvalDispatch else code
  let opcode := BitVec.ofNat 64 (79 + i)
  let r : Nat → Word := fun j =>
    if j == 11 || j == 12 then opcode else BitVec.ofNat 64 (11 * j)
  let target := if i ≤ 107 then
      table + ((readLE m (table + BitVec.ofNat 64 (4 * i)) 4).truncate 32).signExtend 64
    else base + 840
  let mut s : State := ⟨base + 1322, r, m⟩
  for _ in [:16] do
    let some t := step s | throw (IO.userError s!"Failed dispatch at {s.pc} for {opcode}.")
    s := t
    if s.pc == target then break
  unless s.pc == target && (s.pc - base).toNat + 4 ≤ coreRV64EvalScript.size &&
      s.pc.toNat % 2 == 0 && (RV64.fetch s).isSome do
    throw (IO.userError s!"Bad target {s.pc} for {opcode}, expected {target}.")
  for j in [:32] do
    unless [13, 14, 15].contains j || s.regs j == r j do
      throw (IO.userError s!"Register {j} changed dispatching {opcode}.")

private def checkAfterRead (n count : Nat) : IO Unit := do
  let base := coreRV64EvalScriptBase
  let table := coreRV64EvalDispatchBase
  let sp : Word := 0x200000
  let opcode := BitVec.ofNat 64 n
  let code := overlay (fun _ => 0) base coreRV64EvalScript
  let m := overlay code table coreRV64EvalDispatch
  let m := storeLE 4 m (sp + 204) opcode
  let m := store64 m (sp + 56) 0x20e15
  let m := store64 m (sp + 64) 0xfffffffff07e7e10
  let m := store64 m (sp + 72) (BitVec.ofNat 64 count)
  let r : Nat → Word := fun j =>
    match j with
    | 2 => sp
    | 10 => 1
    | 21 | 22 => 0
    | 24 => -1
    | _ => BitVec.ofNat 64 (j * 11)
  let charge := if n > 96 then 1 else 0
  let disabled := [126, 127, 128, 129, 131, 132, 133, 134, 141, 142, 149, 150, 151, 152, 153]
  let target := if n ≤ 78 then base + 1146
    else if count + charge > 201 then base + 742
    else if disabled.contains n then base + 858
    else if n == 171 then base + 5192
    else if n > 186 then base + 840
    else table + ((readLE m (table + BitVec.ofNat 64 (4 * (n - 79))) 4).truncate 32).signExtend 64
  let mut s : State := ⟨base + 400, r, m⟩
  for _ in [:60] do
    let some t := step s | throw (IO.userError s!"Failed at {s.pc} for opcode {n}.")
    s := t
    if s.pc == target then break
  unless s.pc == target && readLE s.mem (sp + 72) 8 == BitVec.ofNat 64 (count + charge) do
    throw (IO.userError s!"Opcode {n} with count {count} reached {s.pc}, expected {target}.")
  let copied := n ≤ 96 || (count < 201 && !disabled.contains n && n != 171)
  unless s.regs 11 == opcode && (!copied || s.regs 12 == opcode) do
    throw (IO.userError s!"Opcode {n} was lost at count {count}.")
  let changed := if n == 171 && count < 201 then [8, 11, 12, 13, 14, 15, 25, 26]
    else [8, 11, 12, 13, 14, 15]
  for j in [:32] do
    unless changed.contains j || s.regs j == r j do
      throw (IO.userError s!"Register {j} changed for opcode {n}, count {count}.")

private def checkSeparator (count pos nextByte n k : Nat) : IO Unit := do
  let base := coreRV64EvalScriptBase
  let sp : Word := 0x200000
  let stack : Word := 0x300000
  let data : Word := 0x400000
  let cursor := 0x500000 + BitVec.ofNat 64 nextByte
  let code := overlay (fun _ => 0) base coreRV64EvalScript
  let m := overlay code coreRV64InverseThreeBase coreRV64InverseThree
  let m := store64 m (sp + 48) 0x500000
  let m := store64 m (sp + 56) 0x20e15
  let m := store64 m (sp + 72) (BitVec.ofNat 64 count)
  let m := store64 m (sp + 80) data
  let m := storeLE 4 m (sp + 204) 171
  let m := store64 m (sp + 208) cursor
  let m := store64 (store64 m stack 0x600000) (stack + 8) (0x600000 + BitVec.ofNat 64 (24 * n))
  let m := store64 (store64 m (sp + 336) 0x700000) (sp + 344)
    (0x700000 + BitVec.ofNat 64 (24 * k))
  let m := store64 m (data + 32) 0xffffffff12345678
  let m := store64 m (data + 40) 0xdecafbad
  let r : Nat → Word := fun j =>
    match j with
    | 2 => sp
    | 9 => stack
    | 10 => 1
    | 21 | 22 => 0
    | 23 => BitVec.ofNat 64 pos
    | 24 => -1
    | 27 => cursor + 1
    | _ => BitVec.ofNat 64 (11 * j)
  let over := decide (n + k > 1000)
  let target := base + if over then 5608 else 372
  let mut s : State := ⟨base + 400, r, m⟩
  for _ in [:80] do
    let some t := step s | throw (IO.userError s!"Failed separator instruction at {s.pc}.")
    s := t
    if s.pc == target then break
  unless s.pc == target && s.regs 23 == BitVec.ofNat 64 (if over then pos else pos + 1) &&
      readLE s.mem (sp + 48) 8 == cursor && readLE s.mem (sp + 208) 8 == cursor &&
      readLE s.mem (sp + 72) 8 == BitVec.ofNat 64 (count + 1) &&
      readLE s.mem (data + 36) 4 == BitVec.ofNat 64 pos &&
      readLE s.mem (data + 32) 4 == 0x12345678 && readLE s.mem (data + 40) 8 == 0xdecafbad do
    throw (IO.userError s!"Bad separator result for {(count, pos, nextByte, n, k)} at {s.pc}.")
  for j in [:32] do
    unless [8, 11, 12, 13, 14, 15, 20, 23, 25, 26].contains j || s.regs j == r j do
      throw (IO.userError s!"Register {j} changed while recording a separator.")

end CoreSpendCheck

/-- Vary each storage choice independently, both pointer arguments and three flag masks. -/
def main : IO Unit := do
  for four in [false, true] do
    CoreSpendCheck.checkStack four 1 0 0 0
    CoreSpendCheck.checkStack four 0x80 0x801 0x4500 2
    CoreSpendCheck.checkStack four 2 0x801 0x4500 42
  IO.println "Both Core targets checked three and four pushes with statuses 0, 2 and 42."
  for n in [1, 22, 27, 28, 201, 202] do
    CoreSpendCheck.checkNumberNops 0 n
  IO.println "Both Core targets checked OP_0 with 1, 22, 27, 28, 201 and 202 NOPs."
  for (value, n) in [((1 : Fin 17), 3), (9, 22), (16, 27), (1, 28), (9, 41), (16, 201),
      (16, 202)] do
    CoreSpendCheck.checkNumberNops value n
  IO.println "Both Core targets checked positive constants through 201 NOPs and rejection at 202."
  for count in [0, 27, 28, 201] do
    for (flags, witness, err, value) in
        [(0, 0, 0x4000, 1), (0, 0x4500, 0, 16), (1, 0x4500, 0, 16), (0x20e15, 0, 0x4000, 9),
          (0x20e15, 0x4500, 0x4000, 16)] do
      CoreSpendCheck.checkNumericUnlock count value flags witness err
  for n in List.finRange 17 do
    if 1 < n.val && n.val < 16 then
      CoreSpendCheck.checkNumericUnlock 0 n 0x20614 0 0x4000
  IO.println "RV64 passed 34 first returns, 22 final handoffs and 12 P2SH saved stacks."
  for count in [0, 27, 28, 201] do
    for locking in [1, 28, 29, 201] do
      CoreSpendCheck.checkNumericUnlock count 16 0x20614 0 0x4000 locking
  IO.println "RV64 passed 16 inherited stack cases with independent OP_NOP counts."

  for (count, locking) in [(0, 1), (27, 28), (28, 29), (201, 201)] do
    CoreSpendCheck.checkNumericUnlock count 16 1 0x4500 0x4000 locking
  for (flags, witness, err) in [(0x801, 0x4400, 0x4000), (0x801, 0x4500, 0x4000),
      (0x801, 0x4500, 0), (1, 0, 0x4000)] do
    CoreSpendCheck.checkNumericUnlock 1 1 flags witness err 23
  IO.println "RV64 passed eight saved stack returns with nonempty locking scripts."

  for n in List.finRange 17 do
    if n != 0 then CoreSpendCheck.checkSavedX n false 1 0 0x4000
  for empty in [false, true] do
    for (witness, err) in [(0x4400, 0x4000), (0x4500, 0), (0x4500, 0x4000)] do
      CoreSpendCheck.checkSavedX 1 true 0x801 witness err empty
  IO.println "x86-64 passed 22 saved stack copies and returns with four deletes each."
  CoreSpendCheck.checkSavedExample
  CoreSpendCheck.checkSavedRV

  for count in [1, 28, 29, 201] do
    for (flags, witness, err) in [(0, 0, 0), (0x20e15, 0x4500, 0x4000)] do
      CoreSpendCheck.checkNopUnlock count (flags != 0) flags witness err
  IO.println "RV64 passed 8 OP_NOP unlocking calls through the final empty stack error."
  for (count, k) in [(1, 0), (28, 28), (29, 27), (201, 201)] do
    for (flags, witness, err, value) in
        [(0, 0, 0x4000, 1), (1, 0x4500, 0, 16), (0x20e15, 0, 0x4000, 9),
          (0x20e15, 0x4500, 0x4000, 16)] do
      CoreSpendCheck.checkNopUnlock count (k > 27) flags witness err (some value) k
  IO.println "RV64 passed 16 pairs of OP_NOP prefixes with positive constants and witness checks."
  for (count, pos, nextByte) in [(0, 0, 1), (2, 4, 17), (200, 9998, 9999)] do
    for (n, k) in [(0, 0), (1, 2), (1000, 0), (0, 1000), (501, 499), (501, 500)] do
      CoreSpendCheck.checkSeparator count pos nextByte n k
  IO.println "RV64 passed 18 separator position, stack limit and cursor checks."
  for count in [0, 200, 201] do
    for n in [:256] do
      CoreSpendCheck.checkAfterRead n count
  IO.println "RV64 passed 768 checks from a successful reader return across the operation limit."
  for bias in [0, 0x10000] do
    for i in [:177] do
      CoreSpendCheck.checkDispatch bias i
  IO.println "RV64 passed 354 dispatch checks across two load addresses."
  for indirect in [false, true] do
    for suffix in [[2, 0, 128], [76, 2, 0, 128], [77, 2, 0, 0, 128], [78, 2, 0, 0, 0, 0, 128]] do
      CoreSpendCheck.checkPayload [1] 1 indirect false 0x4000 suffix (some [0, 128])
  CoreSpendCheck.checkPayload [24] 24 true false 0
    ([77, 8, 2] ++ List.replicate 520 4) (some (List.replicate 520 4))
  CoreSpendCheck.checkPayload [77, 8, 2] 520 true false 0x4000
    ([77, 9, 2] ++ List.replicate 521 9) (some (List.replicate 521 9))
  IO.println "RV64 passed 10 growing second reads with the old allocation overwritten."
  for (encoding, suffix, n) in
      [([77, 9, 2], [], 521), ([77, 10, 2], [81], 522),
       ([78, 9, 2, 0, 0], [76], 521), ([78, 0, 3, 0, 0], [106, 0], 768)] do
    for err in [0, 0x4000] do
      CoreSpendCheck.checkOversize encoding suffix n err
  IO.println "RV64 rejected 8 oversized pushes after freeing the reader allocation."
  let pushes : List (List UInt8 × List UInt8 × Bool) :=
    [([1], [0], false), ([1], [128], false), ([1], [1], true), ([2], [128, 0], true),
      ([2], [0, 128], false), ([76, 2], [0, 3], true), ([24], List.replicate 24 1, true),
      ([77, 20, 0], List.replicate 20 0, false), ([78, 3, 0, 0, 0], [0, 4, 128], true),
      ([78, 8, 2, 0, 0], List.replicate 519 0 ++ [128], false),
      ([22], List.replicate 21 0 ++ [0x87], true), ([75], List.replicate 74 0 ++ [1], true)]
  for (encoding, bytes, truth) in pushes do
    for (flags, witness, err) in
        [(0, 0, 0), (0x20e15, 0x4400, 0x4000), (0x20e15, 0x4500, 0x4000)] do
      CoreSpendCheck.checkSpend encoding bytes truth flags witness err
      CoreSpendCheck.checkSpendX encoding bytes truth flags witness err
  IO.println "RV64 and x86-64 each passed 36 single-push verifier returns including negative zero."
  -- The first case uses the same locking bytes as the closed btcd example.
  let pairs : List (List UInt8 × List UInt8 × List UInt8 × List UInt8 × Bool) :=
    [([1], [0], [76, 1], [1], true), ([1], [1], [2], [0, 128], false),
     ([2], [128, 0], [1], [0], false), ([76, 2], [0, 1], [77, 2, 0], [128, 0], true),
     ([24], List.replicate 24 3, [78, 8, 2, 0, 0], List.replicate 519 0 ++ [128], false),
     ([77, 8, 2], List.replicate 520 0, [24], List.replicate 23 0 ++ [1], true)]
  for (a, bytes, b, payload, truth) in pairs do
    let script := a ++ bytes ++ b ++ payload
    for (flags, witness, err) in
        [(0, 0, 0x4000), (0x801, 0x4400, 0x4000), (0x801, 0x4500, 0x4000), (0x801, 0x4500, 0)] do
      CoreSpendCheck.checkPairRV script bytes payload truth flags witness err
      CoreSpendCheck.checkPairX script bytes payload truth flags witness err
  IO.println "Both Core targets passed 24 two-push spends with stack growth and reader cleanup."
  for (encoding, n) in [([1], 1), ([26], 26), ([75], 75), ([76, 1], 1), ([76, 255], 255),
      ([77, 2, 0], 2), ([77, 0, 1], 256), ([78, 3, 0, 0, 0], 3), ([78, 8, 2, 0, 0], 520)] do
    CoreSpendCheck.checkPayload encoding n true
    if encoding.length + n + 1 ≤ 28 then CoreSpendCheck.checkPayload encoding n false
    for err in [0, 0x4000] do
      CoreSpendCheck.checkPayload encoding n true true err
      if encoding.length + n ≤ 28 then CoreSpendCheck.checkPayload encoding n false true err
  IO.println "RV64 passed 28 nonempty pushes through reader release and interpreter return."
  IO.println "RV64 passed 14 second reader returns with a truncated PUSHDATA4."
  for indirect in [false, true] do
    for (suffix, expected) in
        [([0], []), ([81], []), ([97], []), ([1, 0], [0]), ([2, 4, 9], [4, 9]),
         ([76, 1, 5], [5]), ([77, 1, 0, 128], [128]), ([78, 2, 0, 0, 0, 0, 1], [0, 1])] do
      CoreSpendCheck.checkPayload [2] 2 indirect false 0x4000 suffix (some expected)
  CoreSpendCheck.checkPayload [77, 8, 2] 520 true false 0
    ([77, 8, 2] ++ List.replicate 520 7) (some (List.replicate 520 7))
  IO.println "RV64 passed 17 second reader returns while preserving the original stack item."
  let stackUsers : List UInt8 :=
    [105, 107, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123,
      124, 125, 130, 135, 136, 139, 140, 143, 144, 145, 146, 147, 148, 154, 155, 156,
      157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 172, 173]
  for unlock in [true, false] do
    let name := if unlock then "scriptSig" else "scriptPubKey"
    let disabled : List UInt8 :=
      [126, 127, 128, 129, 131, 132, 133, 134, 141, 142, 149, 150, 151, 152, 153]
    let invalid := [80, 98, 101, 102, 137, 138] ++ (List.range' 187 69).map UInt8.ofNat
    -- If the failing opcode is skipped, OP_1 requests an unexpected allocation.
    for (status, ops) in [(17, stackUsers), (16, disabled), (15, 186 :: invalid), (3, [106])] do
      for op in ops do
        CoreSpendCheck.checkFirstError unlock [97, op, 81] false 0x4000 status
    for (count, op, status) in [(200, (106 : UInt8), 3), (201, 106, 6),
        (201, 80, 15), (201, 126, 6)] do
      let bytes := List.replicate count (97 : UInt8) ++ [op, 81]
      CoreSpendCheck.checkFirstError unlock bytes true 0x4000 status (1800 + 220 * count)
    IO.println s!"RV64 passed 144 {name} opcode failures after OP_NOPs."
    for (count, suffix, err) in [(1, [(1 : UInt8)], 0), (2, [76, 2, 1], 0x4000),
        (201, [77, 1], 0x4000), (202, [78], 0x4000)] do
      let bytes := List.replicate count (97 : UInt8) ++ suffix
      CoreSpendCheck.checkFirstError unlock bytes (decide (28 < bytes.length)) err
        (if count > 201 then 6 else 15) (1800 + 220 * bytes.length)
    IO.println s!"RV64 passed 4 {name} malformed pushes and count priority cases."
    for (op, status) in [(106, 3), (186, 15)] do
      for indirect in [false, true] do
        for err in [0, 0x4000] do
          let bytes := if indirect then [op, 81, 0, 78] else [op]
          CoreSpendCheck.checkFirstError unlock bytes indirect err status
    IO.println s!"RV64 passed 8 {name} OP_RETURN and base OP_CHECKSIGADD cases."
    for op in stackUsers do
      for indirect in [false, true] do
        for err in [0, 0x4000] do
          let bytes := if indirect then [op, 81, 0, 78] else [op]
          CoreSpendCheck.checkFirstError unlock bytes indirect err 17
    IO.println s!"RV64 passed 192 {name} stack underflow cases."
    for op in [80, 98, 101, 102, 137, 138] ++ List.range' 187 69 do
      for indirect in [false, true] do
        for err in [0, 0x4000] do
          let bytes := if indirect then [UInt8.ofNat op, 81, 0, 78] else [UInt8.ofNat op]
          CoreSpendCheck.checkFirstError unlock bytes indirect err 15
    IO.println s!"RV64 passed 300 {name} invalid opcode cases."
    for op in [126, 127, 128, 129, 131, 132, 133, 134, 141, 142, 149, 150, 151, 152, 153] do
      for indirect in [false, true] do
        for err in [0, 0x4000] do
          let bytes := if indirect then [op, 81, 0, 78] else [op]
          CoreSpendCheck.checkFirstError unlock bytes indirect err 16
    IO.println s!"RV64 passed 60 {name} disabled opcode cases."
    for bytes in [[1], [75, 0], [76], [76, 2, 1], [77, 1], [77, 1, 0],
        [78, 1, 0, 0], [78, 255, 255, 255, 255]] do
      for indirect in [false, true] do
        for err in [0, 0x4000] do
          CoreSpendCheck.checkFirstError unlock bytes indirect err 15
    IO.println s!"RV64 passed 32 {name} malformed first pushes."
  for v in [0, 1, 16, 17] do
    for n in [1, 2, 20, 26, 27, 32, 40, 41] do
      CoreSpendCheck.checkProgram v n true
      if n ≤ 26 then CoreSpendCheck.checkProgram v n false
    for indirect in [false, true] do
      CoreSpendCheck.checkProgram v 20 indirect true
  IO.println "RV64 passed 56 witness template cases with the linked allocator on matches."
  for n in [1, 27, 201, 202] do
    CoreSpendCheck.checkNops n
  IO.println "RV64 accepted 1, 27 and 201 OP_NOPs before OP_1 and rejected 202 with error 6."
  for sigIndirect in [false, true] do
    for pkIndirect in [false, true] do
      for witness in [0, 0x4400] do
        for err in [0, 0x4000] do
          for flags in [0, 1, 0x20e15] do
            CoreSpendCheck.checkX none sigIndirect pkIndirect flags witness err
            CoreSpendCheck.checkRV none sigIndirect pkIndirect flags witness err
  IO.println "Both Core machines rejected all 48 empty-script cases after two EvalScript calls."
  for n in List.finRange 17 do
    for sigIndirect in [false, true] do
      for pkIndirect in [false, true] do
        for witness in [0, 0x4400, 0x4500] do
          for err in [0, 0x4000] do
            for flags in [0, 1, 0x20e15] do
              CoreSpendCheck.checkX (some n) sigIndirect pkIndirect flags witness err
              CoreSpendCheck.checkRV (some n) sigIndirect pkIndirect flags witness err
  IO.println <| "Both Core machines passed 1,224 OP_0 through OP_16 verdict, " ++
    "payload and frame checks each."
  IO.println "RV64 passed synthetic and linked operator new. x86-64 passed linked operator new."
  IO.println "All 102 additional RV64 delete stack reuse cases passed."
