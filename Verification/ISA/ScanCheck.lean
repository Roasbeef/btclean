import Lean.Data.Json
import BtcLean.Impl.ISA.RV64.ScanResult
import BtcLean.Impl.ISA.X86.ScanResult

/-!
  # Run both linked OP_SUCCESS scanners against the fork's tokenizer

  Load the file-backed segments from the authenticated fork executables.
  Uninitialized data starts at zero. The fixed test addresses for the
  script, stack, runtime objects and buffer lie below both executables.
  Only the string, boxing and flush helpers receive synthetic returns.
  This is a finite differential check of the successful-access model.
-/

namespace ScanCheck

open BtcLean.Script
open BtcLean.Impl.ISA BtcLean.Impl.ISA.Tokenizer BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.Btcd.RiscV (Word Memory State storeLE store64 readLE put step)

private def initial (image : ByteArray) (base : Word) (parts : List (Word × Nat))
    (slot table : Word) (script : List Nat) : Memory :=
  let m : Memory := fun p =>
    if parts.any (fun (a, n) => (p - a).toNat < n) then image[(p - base).toNat]!.toBitVec
    else 0
  let m := store64 m slot table
  let data := script.toArray
  let m : Memory := fun p => if (p - 0x3000).toNat < data.size then
      (word data[(p - 0x3000).toNat]!).truncate 8 else m p
  store64 m 0x8000 0x5000

-- Reset the buffer before a reservation that would exceed its end.
private def reserve (used n : Nat) : Nat :=
  if used + n ≤ 4096 then used + n else n

-- Derive the expected cursor from the Lean parser, independently of the
-- addresses and the order of instructions in either executable.
private def usage (used : Nat) : (bytes : List UInt8) → Nat
  | [] => used
  | op :: tail =>
    match _h : Token.read op tail with
    | none => reserve used 16
    | some (_, rest) =>
      let next := if op = 0 ∨ 78 < op then reserve used 24 else reserve (reserve used 16) 16
      if isOpSuccess op then next else usage next rest
termination_by bytes => bytes.length
decreasing_by exact Token.read_progress _h

private def enable (m : Memory) (flag : Word) (room : Nat) : Memory :=
  let m := store64 (store64 (store64 m flag 1) (0x6000 + 48) 0xb000) (0xb000 + 208) 0xc000
  store64 (store64 m 0xe550 (0xf560 - word room)) 0xe558 0xf560

private def concat (m : Memory) (parts : List (Word × Word)) : Memory :=
  (message m parts).zipIdx.foldl (fun heap (b, i) =>
    storeLE 1 heap (0x9000 + word i) (b.zeroExtend 64)) m

private def box (m : Memory) (p : Word) : Memory :=
  ([0, 8, 16] : List Word).foldl (fun heap i => store64 heap (0xa000 + i) (readLE m (p + i) 8)) m

private def result (m : Memory) (tok tab pc sp want ok : Word) : Option (String × Word) := do
  guard (sp = want ∧ pc = 0x5000 ∧ (ok = 0 ∨ ok = 1))
  let cursor := readLE m 0xe550 8
  if readLE m (tok + 72) 8 = 0 then
    return (if ok = 1 then "found" else "exhausted", cursor)
  guard (ok = 0 ∧ readLE m (tok + 72) 8 = tab ∧ readLE m (tok + 80) 8 = 0xa000)
  guard (readLE m 0xa000 8 = 27 ∧ readLE m 0xa008 8 = 0x9000)
  let n := (readLE m 0xa010 8).toNat
  guard (59 ≤ n ∧ n ≤ 79)
  return ("malformed", cursor)

private def rv (s : State) : Nat → Option (String × Word)
  | 0 => none
  | n + 1 => do
    let r := s.regs
    if s.pc = btcdRV64WBFlushABIBase then
      guard (r 1 = btcdRV64GCWriteBarrierBase + 118)
      let next := fun i => if [0, 2, 3, 4, 27].contains i then r i else word (0xbad000 + i)
      return ← rv ⟨r 1, next, store64 s.mem 0xe550 0xe560⟩ n
    if s.pc = btcdRV64ConcatString4Base then
      let p := RV64.Next.strings r
      return ← rv ⟨r 1, put (put r 10 0x9000) 11 (word (messageSize p)), concat s.mem p⟩ n
    if s.pc = btcdRV64ConvTBase then
      guard (r 10 = errorType btcdRV64ErrorITab)
      return ← rv ⟨r 1, put r 10 0xa000, box s.mem (r 11)⟩ n
    let t ← step s
    if t.pc = 0x5000 ∧ readLE s.mem s.pc 4 = 0x8067 then
      return ← result t.mem (0x8000 - 104 + 16) btcdRV64ErrorITabBase t.pc (t.regs 2) 0x8000 (t.regs 10)
    rv t n

private def amd (s : X86.State) : Nat → Option (String × Word)
  | 0 => none
  | n + 1 => do
    let r := s.regs
    let ra := readLE s.mem (r 4) 8
    let restored := X86.put r 4 (r 4 + 8)
    if s.pc = btcdAMD64WBFlushABIBase then
      guard (ra = btcdAMD64GCWriteBarrierBase + 141)
      let next := fun i => if i == 4 then r 4 + 8 else if [14, 46, 47].contains i then r i
        else word (0xbad000 + i)
      return ← amd ⟨ra, next, .unknown, store64 s.mem 0xe550 0xe560, s.fsBase⟩ n
    if s.pc = btcdAMD64ConcatString4Base then
      let p := X86.Next.strings r
      let out := X86.put (X86.put restored 0 0x9000) 3 (word (messageSize p))
      return ← amd ⟨ra, out, .unknown, concat s.mem p, s.fsBase⟩ n
    if s.pc = btcdAMD64ConvTBase then
      guard (r 0 = errorType btcdAMD64ErrorITab)
      return ← amd ⟨ra, X86.put restored 0 0xa000, .unknown, box s.mem (r 3), s.fsBase⟩ n
    let t ← X86.step s
    if t.pc = 0x5000 ∧ X86.firstDecode (X86.parcels s.mem s.pc) 15 = some (.ret, 1) then
      return ← result t.mem (0x8000 - 104 + 8) btcdAMD64ErrorITabBase t.pc (t.regs 4) 0x8008 (t.regs 0)
    amd t n

private structure Comparison where
  name : String
  script : List Nat
  expected : String
  deriving Lean.FromJson

private def run (cache : System.FilePath) : IO Unit := do
  let ri ← IO.FS.readBinFile (cache / "btcd-riscv64")
  let xi ← IO.FS.readBinFile (cache / "btcd-amd64")
  let input ← (← IO.getStdin).readToEnd
  let cases : List Comparison ← IO.ofExcept (Lean.Json.parse input >>= Lean.fromJson?)
  unless cases.length == 535 do throw (IO.userError "Expected 535 scanner cases.")
  for c in cases do
    unless c.script.length ≤ 4096 && c.script.all (· < 256) do
      throw (IO.userError s!"Invalid script fixture {c.name}.")
    let script := c.script
    let r : Nat → Word := fun i => match i with
      | 1 => 0x5000
      | 2 => 0x8000
      | 10 => 0x3000
      | 11 | 12 => word script.length
      | 27 => 0x6000
      | _ => 0
    let x : Nat → Word := fun i => match i with
      | 0 => 0x3000
      | 3 | 1 => word script.length
      | 4 => 0x8000
      | 5 => 0x7318
      | 14 => 0x6000
      | _ => 0
    let rm := initial ri 0x10000
      [(0x10000, 4443018), (0x450000, 5968944), (0xa10000, 420544)]
      btcdRV64Slot btcdRV64OpcodesBase script
    let xm := initial xi 0x400000
      [(0x400000, 5726833), (0x977000, 6105552), (0xf4a000, 420672)]
      btcdAMD64Slot btcdAMD64OpcodesBase script
    for room in [0, 16, 64, 4096] do
      let rm := enable rm btcdRV64Barrier room
      let xm := enable xm btcdAMD64Barrier room
      let a := rv ⟨btcdRV64ScanBase, r, rm⟩ 4096
      let b := amd ⟨btcdAMD64ScanBase, x, .unknown, xm, 0⟩ 4096
      let expected := (c.expected, 0xe560 + word (usage (4096 - room) (script.map UInt8.ofNat)))
      unless a == some expected && b == a do
        throw (IO.userError s!"{c.name} with {room} bytes free expected {expected}, got {a} {b}.")
  IO.println s!"Both machines matched all {cases.length} outcomes and cursors at four capacities."

end ScanCheck

/-- Run the scanner corpus supplied by the Go driver on standard input. -/
def main (args : List String) : IO Unit := do
  let [cache] := args | throw (IO.userError "Expected the ISA cache directory.")
  ScanCheck.run cache
