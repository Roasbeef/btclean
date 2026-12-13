import BtcLean.Impl.ISA.RV64.Retry
import BtcLean.Impl.ISA.X86.Retry

/-!
  # Concrete comparisons for both Go write-barrier stubs

  Enter the linked runtime stubs with distinct register values. Check
  that a fitting request returns the old cursor and advances the field.
  An oversized request must reach the flush wrapper before touching the
  cursor. Then supply a flush response that discards the caller-saved
  values and resets the processor's cursor. The linked instructions
  must reload the registers, retry and return. Then run the linked
  tokenizer from its own entry for each width-one byte and check the
  receiver and the filled slots at the caller return.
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

def refill (a : State) (b : X86.State) : State × X86.State :=
  let reset := 0x6560
  let poison := fun i => BitVec.ofNat 64 (0xdead0000 + i)
  let rr := fun i => if [0, 2, 3, 4, 27].contains i then a.regs i else poison i
  let xx := fun i => if i == 4 then b.regs 4 + 8
    else if i == 14 then b.regs i
    else if i == 46 || i == 47 then 0 else poison i
  (⟨a.regs 1, rr, store64 a.mem 0x6550 reset⟩,
   ⟨readLE b.mem (b.regs 4) 8, xx, .unknown, store64 b.mem 0x6550 reset, b.fsBase⟩)

def retry (a : State) (b : X86.State) (r x : Nat → Word) (n : Nat) : Bool := Id.run do
  let (ra, xb) := refill a b
  let some ar := untilExit step State.pc btcdRV64WBFlushABIBase ra 80 | return false
  let some br := untilExit X86.step X86.State.pc btcdAMD64WBFlushABIBase xb 80 | return false
  -- The caller recovers the integer registers and keeps the post-flush vector lanes.
  let expected := fun i => if i < 16 then x i else xb.regs i
  return returns ar br r expected 0x6560 n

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

def loadBytes (m : Memory) (base : Word) (image : Array (BitVec 8)) : Memory :=
  fun a => if h : (a - base).toNat < image.size then image[(a - base).toNat] else m a

def tokenizer (m : Memory) (slot table success flag : Word) (records : Array (BitVec 256))
    (hits : Array (BitVec 8)) (op : Word) : Memory :=
  let m := loadBytes m success hits
  let m : Memory := fun a =>
    let i := (a - table).toNat
    if h : i / 32 < records.size then
      (records[i / 32] >>> (8 * (i % 32))).truncate 8
    else m a
  let m := store64 (store64 (store64 m slot table) flag 1) 0x2010 0x8000
  -- The previous token pushed one byte and left the cursor at byte two.
  let m := store64 m 0x10000 (0x4201 ||| (op <<< 16) ||| 0x51000000)
  let m := store64 (store64 (store64 m 0xb000 0x10000) 0xb008 4) 0xb010 4
  let m := store64 (store64 m 0xb018 (2 <<< 32)) 0xb020 0
  let m := store64 (store64 m 0xb028 (table + 32)) 0xb030 0x10001
  let m := store64 (store64 m 0xb038 1) 0xb040 3
  store64 (store64 m 0xb048 0) 0xb050 0

def published (m : Memory) (table op ptr : Word) : Bool :=
  let record := table + op * 32
  readLE m 0xb01c 4 == 3 && readLE m 0xb020 4 == 1 &&
    readLE m 0xb028 8 == record && readLE m 0xb030 8 == 0 &&
    readLE m 0xb038 8 == 0 && readLE m 0xb040 8 == 0 && readLE m 0xb048 8 == 0 &&
    readLE m 0x6550 8 == ptr + 24 && readLE m ptr 8 == record &&
    readLE m (ptr + 8) 8 == table + 32 && readLE m (ptr + 16) 8 == 0x10001

def checkOne (op : Word) (space : Nat) : Bool := Id.run do
  let room := BitVec.ofNat 64 space
  let rm := initial btcdRV64GCWriteBarrier3 btcdRV64GCWriteBarrier
    btcdRV64GCWriteBarrier3Base btcdRV64GCWriteBarrierBase room
  let rm := loadBytes rm btcdRV64GCWriteBarrier3TrampolineBase btcdRV64GCWriteBarrier3Trampoline
  let rm := loadBytes (loadBytes rm btcdRV64WBFlushABIBase btcdRV64WBFlushABI)
    btcdRV64NextBase btcdRV64Next
  let rm := tokenizer rm btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
    btcdRV64Barrier btcdRV64Opcodes btcdRV64Success op
  let xm := initial btcdAMD64GCWriteBarrier3 btcdAMD64GCWriteBarrier
    btcdAMD64GCWriteBarrier3Base btcdAMD64GCWriteBarrierBase room
  let xm := loadBytes (loadBytes xm btcdAMD64WBFlushABIBase btcdAMD64WBFlushABI)
    btcdAMD64NextBase btcdAMD64Next
  let xm := tokenizer xm btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
    btcdAMD64Barrier btcdAMD64Opcodes btcdAMD64Success op
  let r : Nat → Word := fun i => match i with
    | 1 => 0x5000
    | 2 => 0x9000
    | 10 => 0xb000
    | 27 => 0x2000
    | _ => 0
  let x : Nat → Word := fun i => match i with
    | 0 => 0xb000
    | 4 => 0x9000
    | 5 => 0xc000
    | 14 => 0x2000
    | _ => 0
  let some a := untilExit step State.pc btcdRV64WBFlushABIBase
    ⟨btcdRV64NextBase, r, rm⟩ 140 | return false
  let some b := untilExit X86.step X86.State.pc btcdAMD64WBFlushABIBase
    ⟨btcdAMD64NextBase, x, .unknown, xm, 0xa000⟩ 140 | return false
  let ptr := if space < 24 then 0x6560 else 0x7000
  let mut ar := a
  let mut br := b
  if space < 24 then
    unless a.pc == btcdRV64WBFlushABIBase && b.pc == btcdAMD64WBFlushABIBase do
      return false
    let (ra, xb) := refill a b
    let some u := untilExit step State.pc btcdRV64WBFlushABIBase ra 120 | return false
    let some v := untilExit X86.step X86.State.pc btcdAMD64WBFlushABIBase xb 120 | return false
    ar := u
    br := v
  return ar.pc == 0x5000 && br.pc == 0x5000 && ar.regs 10 == 1 && br.regs 0 == 1 &&
    ar.regs 2 == 0x9000 && br.regs 4 == 0x9008 && br.regs 5 == 0xc000 &&
    ar.regs 27 == 0x2000 && br.regs 14 == 0x2000 && br.fsBase == 0xa000 &&
    published ar.mem btcdRV64OpcodesBase op ptr && published br.mem btcdAMD64OpcodesBase op ptr

def run : IO Unit := do
  for three in [false, true] do
    for space in [0, 8, 15, 16, 17, 23, 24, 25, 32] do
      unless check three space do
        throw (IO.userError s!"Barrier mismatch for three={three}, space={space}")
  IO.println "Both stubs on both machines matched nine capacities, including flush and retry."

  for op in 0 :: (List.range 177).map (· + 79) do
    for space in [16, 24, 32] do
      unless checkOne (BitVec.ofNat 64 op) space do
        throw (IO.userError s!"Width-one mismatch for opcode={op}, space={space}")
  IO.println "All 178 width-one opcodes matched on both targets after flush, exact fit and spare room."

#eval run

end BarrierCheck
