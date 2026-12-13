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

def matchesVector (m : Memory) (room : Option (Nat × Nat)) (data : List UInt8) : Bool :=
  match room with
  | none => true
  | some (cap, _) =>
    let buf := buffer cap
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
  let some rt := rv ⟨rp, r, withVector rm room⟩ fuel | return false
  let some xt := amd ⟨xp, x, .unknown, withVector xm room, 0x6000⟩ fuel | return false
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

#eval run

end CoreCheck
