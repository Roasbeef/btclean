import BtcLean.Impl.ISA.RV64.Reserve
import BtcLean.Impl.ISA.X86.Reserve

/-!
  # Concrete comparisons for both Go write-barrier stubs

  Enter the linked runtime stubs with distinct register values. Check
  that a fitting request returns the old cursor and advances the field.
  An oversized request must reach the flush wrapper before touching the
  cursor. No synthetic runtime response is needed to check this boundary.
-/

namespace BarrierCheck

open BtcLean.Impl.ISA BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.Btcd.RiscV (Word Memory State store64 readLE step)

def initial (stub helper : Array (BitVec 8)) (base entry room : Word) : Memory :=
  let m : Memory := fun p =>
    if h : (p - base).toNat < stub.size then stub[(p - base).toNat]
    else if h : (p - entry).toNat < helper.size then helper[(p - entry).toNat]
    else 0xab
  let m := store64 m (0x2000 + 48) 0x3000
  let m := store64 m (0x3000 + 208) 0x4000
  let m := store64 m (0x4000 + 0x2550) 0x7000
  let m := store64 m (0x4000 + 0x2558) (0x7000 + room)
  store64 m 0x9000 0x5000

def untilExit {α : Type} (next : α → Option α) (pc : α → Word) (flush : Word)
    (s : α) : Nat → Option α
  | 0 => none
  | n + 1 => do
    if pc s == 0x5000 || pc s == flush then return s
    untilExit next pc flush (← next s) n

def check (three : Bool) (space : Nat) : Bool := Id.run do
  let n := if three then 24 else 16
  let room := BitVec.ofNat 64 space
  let (rb, rs) := if three then (btcdRV64GCWriteBarrier3Base, btcdRV64GCWriteBarrier3)
    else (btcdRV64GCWriteBarrier2Base, btcdRV64GCWriteBarrier2)
  let (xb, xs) := if three then (btcdAMD64GCWriteBarrier3Base, btcdAMD64GCWriteBarrier3)
    else (btcdAMD64GCWriteBarrier2Base, btcdAMD64GCWriteBarrier2)
  let rm := initial rs btcdRV64GCWriteBarrier rb btcdRV64GCWriteBarrierBase room
  let xm := initial xs btcdAMD64GCWriteBarrier xb btcdAMD64GCWriteBarrierBase room
  let r : Nat → Word := fun i => match i with
    | 1 => 0x5000
    | 2 => 0x9000
    | 27 => 0x2000
    | _ => BitVec.ofNat 64 (0x1000 + i)
  let x : Nat → Word := fun i => match i with
    | 4 => 0x9000
    | 14 => 0x2000
    | _ => BitVec.ofNat 64 (0x1000 + i)
  let some a := untilExit step State.pc btcdRV64WBFlushABIBase ⟨rb, r, rm⟩ 80 | return false
  let some b := untilExit X86.step X86.State.pc btcdAMD64WBFlushABIBase
      ⟨xb, x, .unknown, xm, 0xa000⟩ 80 | return false
  let cursor := if n ≤ space then 0x7000 + BitVec.ofNat 64 n else 0x7000
  unless [a.mem, b.mem].all (fun m => readLE m 0x6550 8 == cursor &&
      readLE m 0x6558 8 == 0x7000 + room && readLE m 0x7000 8 == 0xabababababababab) do
    return false
  unless b.fsBase == 0xa000 do return false
  if n > space then
    return a.pc == btcdRV64WBFlushABIBase && a.regs 1 == btcdRV64GCWriteBarrierBase + 118 &&
      a.regs 2 == 0x9000 - 216 && a.regs 27 == r 27 &&
      b.pc == btcdAMD64WBFlushABIBase && b.regs 4 == 0x9000 - 128 && b.regs 14 == x 14 &&
      readLE b.mem (b.regs 4) 8 == btcdAMD64GCWriteBarrierBase + 141
  return a.pc == 0x5000 && b.pc == 0x5000 && a.regs 24 == 0x7000 && b.regs 11 == 0x7000 &&
    b.regs 4 == x 4 + 8 && ((List.range 32).all fun i => i == 24 || i == 31 || a.regs i == r i) &&
    ((List.range 48).all fun i => i == 4 || i == 11 || b.regs i == x i)

def run : IO Unit := do
  for three in [false, true] do
    for space in [0, 8, 15, 16, 17, 23, 24, 25, 32] do
      unless check three space do
        throw (IO.userError s!"Barrier mismatch for three={three}, space={space}")
  IO.println "Both stubs on both machines matched nine capacities through RET or the flush call."

#eval run

end BarrierCheck
