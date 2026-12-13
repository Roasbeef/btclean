import BtcLean.Impl.ISA.RV64.GetOp
import BtcLean.Impl.ISA.X86.GetOp
import BtcLean.Script.SigOps.Count
import BtcLean.Impl.ISA.Core.Filled

/-!
  # Concrete Core reader and counter checks

  Run the two linked symbols on synthetic caller states, with a nonzero
  guard and distinct saved register values. These finite comparisons
  exercise the machine definitions. The return proofs live in BtcLean.
-/

namespace CoreCheck

open BtcLean.Impl.ISA BtcLean.Impl.ISA.Tokenizer BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.Btcd.RiscV (Word Memory State storeLE store64 readLE step)
open BtcLean.Script

def initial (reader counter : Array (BitVec 8)) (base entry : Word)
    (script : List UInt8) : Memory :=
  let data := script.toArray
  let obj : Word := if data.size ≤ 28 then 0x3000 else 0x4000
  let m : Memory := fun p =>
    if h : (p - base).toNat < reader.size then reader[(p - base).toNat]
    else if h : (p - entry).toNat < counter.size then counter[(p - entry).toNat]
    else if h : (p - 0x3000).toNat < data.size then data[(p - 0x3000).toNat].toBitVec
    else 0
  let m := if data.size ≤ 28 then m else store64 m obj 0x3000
  let m := storeLE 4 m (obj + 28) (word (if data.size ≤ 28 then data.size else data.size + 29))
  let m := store64 m 0x2000 0x3000
  let m := store64 m 0x2008 0xabababababababab
  let m := store64 m (coreRV64GetOpBase + 0x6b153e) 0x6028
  let m := store64 m 0x6028 0xc0ffee
  store64 m 0x8008 0x5000

def rv (s : State) : Nat → Option State
  | 0 => none
  | n + 1 => do
    let t ← step s
    if t.pc = 0x5000 then
      guard (readLE s.mem s.pc 2 = 0x8082)
      return t
    rv t n

def amd (s : X86.State) : Nat → Option X86.State
  | 0 => none
  | n + 1 => do
    let t ← X86.step s
    if t.pc = 0x5000 then
      guard (X86.firstDecode (X86.parcels s.mem s.pc) 15 = some (.ret, 1))
      return t
    amd t n

def buffer (cap : Nat) : Word := if cap = 0 then 0 else 0x7000

def withVector (m : Memory) (room : Option (Nat × Nat)) : Memory :=
  match room with
  | none => m
  | some (cap, used) =>
    let buf := buffer cap
    let bytes : Memory := fun p =>
      if (p - (buf - 1)).toNat ≤ cap + 1 then 0xdd else m p
    let header := store64 bytes 0x2010 buf
    let filled := store64 header 0x2018 (buf + word used)
    store64 filled 0x2020 (buf + word cap)

-- Run to the actual call target, then supply a deterministic helper
-- response. The new buffer begins with sentinel bytes. Neither response
-- knows the expected token, cursor, Boolean or copied byte values.
def reach {α : Type} (next : α → Option α) (pc : α → Word) (target : Word)
    (s : α) : Nat → Option α
  | 0 => none
  | fuel + 1 => do
    if pc s = target then return s
    reach next pc target (← next s) fuel

def fresh : Word := 0x7400

def allocated (m : Memory) (n : Nat) : Memory := fun p =>
  if (p - (fresh - 1)).toNat ≤ n + 1 then 0xdd else m p

def released (m : Memory) (cap : Nat) : Memory := fun p =>
  if (p - buffer cap).toNat < cap then 0xee else m p

def clobber (saved : List Nat) (r : Nat → Word) (i : Nat) : Word :=
  if saved.contains i then r i else word (0xbad000 + i)

def rvGrowth (s : State) (cap n fuel : Nat) : Option State := do
  let a ← reach step State.pc coreRV64OperatorNewBase s fuel
  guard (a.regs 10 = word n && a.regs 1 = coreRV64GetOpBase + 318 &&
    a.regs 2 = s.regs 2 - 112)
  let keep := [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
  let t : State := ⟨a.regs 1, (fun i => if i = 10 then fresh else clobber keep a.regs i),
    allocated a.mem n⟩
  if cap = 0 then return ← rv t fuel
  let d ← reach step State.pc coreRV64SizedDeleteBase t fuel
  guard (d.regs 10 = buffer cap && d.regs 11 = word cap &&
    d.regs 1 = coreRV64GetOpBase + 370 && d.regs 2 = a.regs 2)
  rv ⟨d.regs 1, clobber keep d.regs, released d.mem cap⟩ fuel

def amdGrowth (s : X86.State) (cap n fuel : Nat) : Option X86.State := do
  let a ← reach X86.step X86.State.pc coreAMD64OperatorNewBase s fuel
  let link := readLE a.mem (a.regs 4) 8
  guard (a.regs 7 = word n && link = coreAMD64GetOpBase + 409 &&
    a.regs 4 = s.regs 4 - 96)
  let keep := [3, 5, 12, 13, 14, 15]
  let pop := fun (r : Nat → Word) i => if i = 4 then r 4 + 8 else clobber keep r i
  let t : X86.State := ⟨link, (fun i => if i = 0 then fresh else pop a.regs i),
    .unknown, allocated a.mem n, a.fsBase⟩
  if cap = 0 then return ← amd t fuel
  let d ← reach X86.step X86.State.pc coreAMD64SizedDeleteBase t fuel
  let back := readLE d.mem (d.regs 4) 8
  guard (d.regs 7 = buffer cap && d.regs 6 = word cap &&
    back = coreAMD64GetOpBase + 479 && d.regs 4 = a.regs 4)
  amd ⟨back, pop d.regs, .unknown, released d.mem cap, d.fsBase⟩ fuel

def matchesVector (m : Memory) (room : Option (Nat × Nat)) (data : List UInt8) : Bool :=
  match room with
  | none => true
  | some (cap, _) =>
    let buf := if cap < data.length then fresh else buffer cap
    let cap := max cap data.length
    readLE m 0x2010 8 == buf && readLE m 0x2018 8 == buf + word data.length &&
      readLE m 0x2020 8 == buf + word cap && m (buf - 1) == 0xdd &&
      (List.range (cap + 1)).all fun i =>
        m (buf + word i) == (data[i]?.getD 0xdd).toBitVec

def check (script : List UInt8) (mode : Option Bool)
    (room : Option (Nat × Nat) := none) : Bool := Id.run do
  let vec : Word := if room.isSome then 0x2010 else 0
  let obj : Word := if script.length ≤ 28 then 0x3000 else 0x4000
  let a : Word := if mode.isSome then obj else 0x2000
  let b : Word := match mode with
    | some accurate => if accurate then 1 else 0
    | none => 0x3000 + word script.length
  let r : Nat → Word := fun i => match i with
    | 1 => 0x5000
    | 2 => 0x8000
    | 10 => a
    | 11 => b
    | 12 => 0x2008
    | 13 => vec
    | _ => word (0x1000 + i)
  let x : Nat → Word := fun i => match i with
    | 1 => vec
    | 2 => 0x2008
    | 4 => 0x8008
    | 6 => b
    | 7 => a
    | _ => word (0x1000 + i)
  let rm := initial coreRV64GetOp coreRV64SigOps coreRV64GetOpBase coreRV64SigOpsBase script
  let xm := initial coreAMD64GetOp coreAMD64SigOps coreAMD64GetOpBase coreAMD64SigOpsBase script
  let rp := if mode.isSome then coreRV64SigOpsBase else coreRV64GetOpBase
  let xp := if mode.isSome then coreAMD64SigOpsBase else coreAMD64GetOpBase
  let fuel := 200 + 160 * script.length
  let n := (Core.Output.payload script).length
  let cap := (room.getD (n, 0)).1
  let rs : State := ⟨rp, r, withVector rm room⟩
  let xs : X86.State := ⟨xp, x, .unknown, withVector xm room, 0x6000⟩
  let some rt := (if cap < n then rvGrowth rs cap n fuel else rv rs fuel) | return false
  let some xt := (if cap < n then amdGrowth xs cap n fuel else amd xs fuel) | return false
  unless [1, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27].all
      (fun i => rt.regs i == r i) do return false
  unless [3, 5, 12, 13, 14, 15].all (fun i => xt.regs i == x i) &&
      xt.regs 4 == 0x8010 && xt.fsBase == 0x6000 do return false
  match mode with
  | some accurate =>
    let count := word (sigOpCount accurate script)
    return rt.regs 10 == count && xt.regs 0 == count
  | none =>
    let (ok, op, advance) : Word × Word × Nat := match Scan.read script with
      | none => (0, 255, Core.failedAdvance script)
      | some (t, tail) => (1, word t.opcode.toNat, script.length - tail.length)
    return rt.regs 10 == ok && xt.regs 0 == ok && [rt.mem, xt.mem].all fun m =>
      readLE m 0x2000 8 == 0x3000 + word advance &&
      readLE m 0x2008 4 == op && readLE m 0x200c 4 == 0xabababab &&
      matchesVector m room (Core.Output.payload script)

def scripts : List (List UInt8) :=
  (List.range 256).map (fun n => [n.toUInt8]) ++
  (List.range 18).map (fun n => [(n + 80).toUInt8, 0xae, 0xad, 0xaf]) ++
  [[], [2, 0xac, 0xad, 0xae], [76, 1, 0xac, 0xad], [77, 0], [77, 1, 0, 0xac],
   [78, 1, 0, 0, 0], [78, 1, 0, 0, 0, 0xaf], [78, 0, 0, 0, 128],
   [78, 255, 255, 255, 255], [0xac, 0x51, 0xae, 0x60, 0xaf, 76, 2, 0xac],
   List.replicate 28 0xac, List.replicate 29 0xaf, 29 :: List.replicate 29 0xac]

def run : IO Unit := do
  for script in scripts do
    for mode in [none, some false, some true] do
      unless check script mode do
        throw (IO.userError s!"Mismatch on {script} in mode {mode}")
    let n := (Core.Output.payload script).length
    for room in [(n, 0), (n + 5, n + 5)] do
      unless check script none (some room) do
        throw (IO.userError s!"Vector mismatch on {script} with (capacity, used) = {room}")
  IO.println s!"Both machines matched three reader modes and two counters on {scripts.length} scripts."

def growthCases : List (List UInt8 × List UInt8) :=
  [1, 2, 3, 4, 5].flatMap fun n =>
    let data := (List.range n).map (fun i => (0xab + i).toUInt8)
    [[n.toUInt8], [76, n.toUInt8], [77, n.toUInt8, 0], [78, n.toUInt8, 0, 0, 0]].map
      fun head => (head ++ data ++ [0xff], data)

def growth : IO Unit := do
  for (script, data) in growthCases do
    unless Core.Output.payload script == data do
      throw (IO.userError s!"Bad growth payload for {script}, expected {data}")
    for cap in List.range data.length do
      unless check script none (some (cap, cap)) do
        throw (IO.userError s!"Growth mismatch on {script} with capacity {cap}")
  IO.println "Both machines matched growing pushes, including null and non-null old buffers."

#eval run
#eval growth

end CoreCheck
