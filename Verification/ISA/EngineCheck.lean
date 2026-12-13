import BtcLean.Impl.ISA.RV64.EngineResult

/-!
  # RV64 btcd execution of one-byte locking scripts

  Use the pinned fork executable and run NewEngine followed by Execute.
  The only synthetic transitions are newobject, makeslice and convT.
  The linked caller chooses the allocation type and the boxing payload.
  Both the ignored DropN error and any final rejection are checked.
-/

namespace EngineCheck

open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word errorType)
open BtcLean.Impl.Btcd.RiscV (Word Memory State store64 storeLE readLE step)

private def vm : Word := 0x4000000
private def pair : Word := vm + 0x10000
private def mainStack : Word := vm + 0x20000
private def altStack : Word := vm + 0x30000
private def payload : Word := vm + 0x40000
private def discarded : Word := vm + 0x50000
private def failure : Word := vm + 0x60000

-- All three file-backed segments have the same address minus offset.
-- The zero-filled suffix includes the live opcode pointer and barrier.
private def initial (file : ByteArray) (index op : Word) : Memory :=
  let image : Memory := fun p =>
    if 0x10000 ≤ p && p.toNat < 0xa10000 + 420544 then file[(p - 0x10000).toNat]!.toBitVec
    else 0
  let m := store64 image btcdRV64Slot btcdRV64OpcodesBase
  let m := store64 (store64 (store64 m 0x2008 0x3000) 0x2010 3) 0x2018 3
  let m := store64 (store64 (store64 m 0x3000 0x4000) 0x3008 0x4100) 0x3010 0x4200
  -- Give the other inputs a valid one-byte script to distinguish the selected index.
  let m := ([0, 1, 2] : List Word).foldl (fun heap i =>
    let a := 0x4028 + 256 * i
    if i == index then heap
    else store64 (store64 (store64 heap a 0x1100) (a + 8) 1) (a + 16) 1) m
  let m := store64 (store64 m 0x6010 0x7000) 0x8000 0x5000
  storeLE 1 m 0x1000 op

private def entry (index flags : Word) : Nat → Word
  | 1 => 0x5000
  | 2 => 0x8000
  | 10 => 0x1000
  | 11 | 12 => 1
  | 13 => 0x2000
  | 14 => index
  | 15 => flags
  | 27 => 0x6000
  | _ => 0

-- Reserve disjoint 64 KiB windows in initially zero memory. Poison
-- caller-saved registers so a stale argument cannot survive by accident.
private def response (s : State) (ptr : Word) (heap : Memory) : State :=
  let regs := fun j => match j with
    | 0 => 0
    | 2 | 3 | 4 | 27 => s.regs j
    | 10 => ptr
    | _ => 0xdead
  ⟨s.regs 1, regs, heap⟩

private def boxed (m : Memory) (a code : Word) (message : String) : Bool :=
  let bytes := message.toUTF8
  let data := readLE m (a + 8) 8
  readLE m a 8 == code && readLE m (a + 16) 8 == word bytes.size &&
    (List.range bytes.size).all fun i => m (data + word i) == bytes[i]!.toBitVec

private def dropped (m : Memory) (a : Word) : Bool :=
  boxed m a 28 "attempt to drop fewer than one item from stack"

private def rejected (m : Memory) (a : Word) : Bool :=
  boxed m a 10 "false stack entry at end of script execution"

private def runtime (s : State) (op : Word) (count : Nat) : Option State := do
  let a := s.regs 10
  let size := readLE s.mem a 8
  if s.pc == btcdRV64NewObjectBase then
    if count == 0 then
      guard (a == btcdRV64EngineTypeBase && size == 440)
      return response s vm s.mem
    guard (count == 1 && a == btcdRV64ScriptPairTypeBase && size == 48)
    return response s pair s.mem
  if s.pc == btcdRV64MakeSliceBase then
    guard (s.regs 11 == 0)
    if count == 4 then
      guard (op != 0 && a == btcdRV64ByteTypeBase && size == 1 && s.regs 12 == 9)
      return response s payload s.mem
    guard (a == btcdRV64ByteSliceTypeBase && size == 24)
    if count == 2 then
      guard (s.regs 12 == 1003)
      return response s mainStack s.mem
    guard (count == 3 && s.regs 12 == 1000)
    return response s altStack s.mem
  guard (s.pc == btcdRV64ConvTBase && a == errorType btcdRV64ErrorITab &&
    a == readLE s.mem (btcdRV64ErrorITabBase + 8) 8 && size == 24)
  let src := s.regs 11
  let drop := count == (if op == 0 then 4 else 5)
  guard (if drop then dropped s.mem src else op == 0 && count == 5 && rejected s.mem src)
  let dest := if drop then discarded else failure
  let m := ([0, 8, 16] : List Word).foldl
    (fun heap i => store64 heap (dest + i) (readLE s.mem (src + i) 8)) s.mem
  return response s dest m

private def header (m : Memory) (a data len cap : Word) : Bool :=
  readLE m a 8 == data && readLE m (a + 8) 8 == len && readLE m (a + 16) 8 == cap

private def constructed (s : State) (flags index : Word) : Bool :=
  let m := s.mem
  s.regs 10 == vm && s.regs 11 == 0 && s.regs 12 == 0 && readLE m vm 4 == flags &&
    header m (vm + 16) 0x3000 3 3 && readLE m (vm + 72) 8 == index &&
    header m (vm + 128) pair 2 2 && readLE m (vm + 152) 8 == 1 &&
    header m pair 0 0 0 && header m (pair + 24) 0x1000 1 1 &&
    header m (vm + 176) 0x1000 1 1 && header m (vm + 288) mainStack 0 1003 &&
    header m (vm + 320) altStack 0 1000

private def finished (s : State) (op : Word) : Bool :=
  let m := s.mem
  readLE m (vm + 152) 8 == 2 && header m (vm + 288) mainStack 0 1003 &&
    header m (vm + 320) altStack 0 1000 && dropped m discarded &&
    if op == 0 then
      s.regs 10 == btcdRV64ErrorITabBase && s.regs 11 == failure && rejected m failure
    else
      s.regs 10 == 0 && s.regs 11 == 0 && readLE m payload 1 == op - 80

private def run (file : ByteArray) (index flags op : Word) : IO Unit := do
  let mut s : State := ⟨btcdRV64NewEngineBase, entry index flags, initial file index op⟩
  let mut execute := false
  let mut calls := 0
  for _ in [:1500] do
    if [btcdRV64NewObjectBase, btcdRV64MakeSliceBase, btcdRV64ConvTBase].contains s.pc then
      let some next := runtime s op calls
        | throw (IO.userError s!"Unexpected call {calls} at {s.pc}, link {s.regs 1}.")
      calls := calls + 1
      s := next
    else
      let some next := step s | throw (IO.userError s!"No instruction at {s.pc}.")
      if next.pc != 0x5000 then
        s := next
        continue
      unless readLE s.mem s.pc 4 == 0x8067 && next.regs 2 == 0x8000 &&
          readLE next.mem 0x8000 8 == 0x5000 && next.regs 27 == 0x6000 do
        throw (IO.userError s!"Bad return from {s.pc}.")
      if execute then
        unless calls == 6 && finished next op do
          throw (IO.userError s!"Unexpected Execute result for {op}, {index}, {flags}.")
        return
      unless calls == 4 && constructed next flags index do
        throw (IO.userError s!"Unexpected NewEngine result for {op}, {index}, {flags}.")
      execute := true
      let regs := fun j => if j == 1 then 0x5000 else next.regs j
      s := ⟨btcdRV64ExecuteBase, regs, next.mem⟩
  throw (IO.userError s!"Execution did not return at {s.pc}.")

end EngineCheck

/-- Replay all seventeen constants with and without P2SH and each input position. -/
def main (args : List String) : IO Unit := do
  let [cache] := args | throw (IO.userError "Expected the ISA cache directory.")
  let file ← IO.FS.readBinFile (System.FilePath.mk cache / "btcd-riscv64")
  for index in [0, 1, 2] do
    for flags in [0, 1] do
      for n in [:17] do
        let op := if n == 0 then 0 else 80 + n
        EngineCheck.run file index flags (BitVec.ofNat 64 op)
  IO.println "RV64 btcd matched 102 constructor and Execute pairs with six runtime calls each."
