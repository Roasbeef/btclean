import BtcLean.Impl.ISA.RV64.Retry
import BtcLean.Impl.ISA.X86.Retry

/-!
  # Concrete comparisons for both Go write-barrier stubs

  Enter the linked runtime stubs with distinct register values. Check
  that a fitting request returns the old cursor and advances the field.
  An oversized request must reach the flush wrapper before touching the
  cursor. Then supply a flush response that discards the caller-saved
  values and resets the processor's cursor. The linked instructions
  must reload the registers, retry and return.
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

def returns (a : State) (b : X86.State) (r x : Nat → Word) (start : Word) (n : Nat) : Bool :=
  a.pc == 0x5000 && b.pc == 0x5000 && a.regs 24 == start && b.regs 11 == start &&
    b.regs 4 == x 4 + 8 && b.fsBase == 0xa000 &&
    ((List.range 32).all fun i => i == 24 || i == 31 || a.regs i == r i) &&
    ((List.range 48).all fun i => i == 4 || i == 11 || b.regs i == x i) &&
    [a.mem, b.mem].all fun m => readLE m 0x6550 8 == start + BitVec.ofNat 64 n &&
      readLE m start 8 == 0xabababababababab

def retry (a : State) (b : X86.State) (r x : Nat → Word) (n : Nat) : Bool := Id.run do
  let reset := 0x6560
  let poison := fun i => BitVec.ofNat 64 (0xdead0000 + i)
  let rr := fun i => if [0, 2, 3, 4, 27].contains i then a.regs i else poison i
  let xx := fun i => if i == 4 then b.regs 4 + 8
    else if i == 14 then b.regs i
    else if i == 46 || i == 47 then 0 else poison i
  let some ar := untilExit step State.pc btcdRV64WBFlushABIBase
      ⟨a.regs 1, rr, store64 a.mem 0x6550 reset⟩ 80 | return false
  let some br := untilExit X86.step X86.State.pc btcdAMD64WBFlushABIBase
      ⟨readLE b.mem (b.regs 4) 8, xx, .unknown, store64 b.mem 0x6550 reset, b.fsBase⟩ 80
    | return false
  -- The caller recovers the integer registers and keeps the post-flush vector lanes.
  let expected := fun i => if i < 16 then x i else xx i
  return returns ar br r expected reset n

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
    unless a.pc == btcdRV64WBFlushABIBase && a.regs 1 == btcdRV64GCWriteBarrierBase + 118 &&
      a.regs 2 == 0x9000 - 216 && a.regs 27 == r 27 &&
      b.pc == btcdAMD64WBFlushABIBase && b.regs 4 == 0x9000 - 128 && b.regs 14 == x 14 &&
      readLE b.mem (b.regs 4) 8 == btcdAMD64GCWriteBarrierBase + 141 do return false
    return retry a b r x n
  return returns a b r x 0x7000 n

def run : IO Unit := do
  for three in [false, true] do
    for space in [0, 8, 15, 16, 17, 23, 24, 25, 32] do
      unless check three space do
        throw (IO.userError s!"Barrier mismatch for three={three}, space={space}")
  IO.println "Both stubs on both machines matched nine capacities, including flush and retry."

#eval run

end BarrierCheck
