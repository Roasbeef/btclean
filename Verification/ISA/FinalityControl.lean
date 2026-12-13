import BtcLean.Impl.ISA.RV64.FinalityDecode
import BtcLean.Impl.ISA.X86.Machine
import BtcLean.Impl.ISA.X86.Boundaries

/-!
  # Executable control for lock-time equality

  A transaction with lock time 1 at height 1 and a nonfinal sequence must
  fail the cutoff. The driver rebinds the same symbol to a legal branch
  taking the equality case. Both runs must retire RET at the expected PC.
  These are executable checks of one input, separate from the universal proofs.
-/

namespace FinalityControl

open BtcLean.Impl.ISA BtcLean.Impl.ISA.FinalityImages
open BtcLean.Impl.Btcd.RiscV (Word Memory State storeLE store64 step readLE)
open BtcLean.Impl.Btcd.RiscV.Text (text)

private def heap (base : Word) (bytes : Array (BitVec 8)) : Memory :=
  let m := text base bytes
  let m := store64 m 0x1000 0x2000
  let m := store64 m 0x2008 0x3000
  let m := store64 m 0x2010 1
  let m := storeLE 4 m 0x2038 1
  let m := store64 m 0x3000 0x4000
  let m := storeLE 4 m 0x4058 0
  store64 m 0x8000 0x5000

private def runRV (compressed : Bool) (s : State) : Nat → Option Word
  | 0 => none
  | fuel + 1 => do
    let t ← step s
    let ret := if compressed then readLE s.mem s.pc 2 == 0x8082
      else readLE s.mem s.pc 4 == 0x8067
    if ret then
      guard (t.pc = 0x5000)
      return t.regs 10
    runRV compressed t fuel

private def runX86 (s : X86.State) : Nat → Option Word
  | 0 => none
  | fuel + 1 => do
    let t ← X86.step s
    if X86.firstDecode (X86.parcels s.mem s.pc) 15 = some (.ret, 1) then
      guard (t.pc = 0x5000)
      return t.regs 0
    runX86 t fuel

/-- Execute a btcd RV64 helper on the equality case. -/
def btcdRiscV (bytes : Array (BitVec 8)) : Option Word :=
  let r : Nat → Word := fun i => match i with
    | 1 => 0x5000
    | 2 => 0x8000
    | 10 => 0x1000
    | 11 => 1
    | _ => 0
  runRV false ⟨btcdRV64Entry, r, heap btcdRV64Entry bytes⟩ 64

/-- Execute a btcd x86-64 helper on the equality case. -/
def btcdX86 (bytes : Array (BitVec 8)) : Option Word :=
  let r : Nat → Word := fun i => match i with
    | 0 => 0x1000
    | 3 => 1
    | 4 => 0x8000
    | _ => 0
  runX86 ⟨btcdAMD64Entry, r, .unknown, heap btcdAMD64Entry bytes, 0⟩ 64

private def coreHeap (base : Word) (bytes : Array (BitVec 8)) : Memory :=
  let m := text base bytes
  let m := store64 m 0x1000 0x3000
  let m := store64 m 0x1008 (0x3000 + 104)
  let m := storeLE 4 m (0x1000 + 52) 1
  let m := storeLE 4 m (0x3000 + 72) 0
  let m := store64 m 0x8000 0x5000
  store64 m 0x6028 0x7e314ef89ea45600

/-- Execute the relocated Core RV64 helper with its guard reached via the GOT. -/
def coreRiscV (bytes : Array (BitVec 8)) : Option Word :=
  let base := 0x1000000 + coreRV64Entry
  let m := store64 (coreHeap base bytes) (base + 0x9d62b2) 0x6028
  let r : Nat → Word := fun i => match i with
    | 1 => 0x5000
    | 2 => 0x8000
    | 10 => 0x1000
    | 11 => 1
    | _ => 0
  runRV true ⟨base, r, m⟩ 64

/-- Execute the relocated Core x86-64 helper with the FS-relative guard. -/
def coreX86 (bytes : Array (BitVec 8)) : Option Word :=
  let base := 0x1000000 + coreAMD64Entry
  let r : Nat → Word := fun i => match i with
    | 4 => 0x8000
    | 6 => 1
    | 7 => 0x1000
    | _ => 0
  runX86 ⟨base, r, .unknown, coreHeap base bytes, 0x6000⟩ 64

end FinalityControl
