import BtcLean.Script.Bool
import BtcLean.Script.Spend.WitnessProgram
import BtcLean.Impl.ISA.WitnessImages
import BtcLean.Impl.ISA.RV64.Replay
import BtcLean.Impl.ISA.RV64.EngineResult
import BtcLean.Impl.ISA.RV64.EngineWitnessZeroMemory
import BtcLean.Impl.ISA.RV64.EngineWitnessPushMemory
import BtcLean.Impl.ISA.X86.Replay
import BtcLean.Impl.ISA.X86.EngineResult
import BtcLean.Impl.ISA.X86.EngineWitnessZeroMemory
import BtcLean.Impl.ISA.X86.EngineWitnessPushMemory

/-!
  # RV64 and x86-64 btcd constructor and execution replays

  Use the pinned fork executables and run NewEngine followed by Execute.
  The modeled runtime calls are newobject, makeslice, convT and concatstring4.
  The linked caller chooses the allocation type and the boxing payload.
  Both the ignored DropN error and any final rejection are checked.
  OP_0 with trailing OP_NOPs must reject after consuming every token.
  OP_1 through OP_16 must retain their one-byte payload through the same loop.
  At the 202nd OP_NOP the engine keeps the item and returns ErrTooManyOperations.
  Witness trials give the selected input the opposite presence bit from its peers.
  Both initialized ELF replays check the OP_1, OP_0 OP_NOP and two-push fixtures.
  Single-push runs check both payload slices, the final pop and any error copy.
  Push sequences check each Step and the surviving stack after the final pop.
  At 1,001 data pushes, the stack-size error leaves every item in place.
  Additional runs check pushed data, the P2SH marker and early rejection.
-/

namespace EngineCheck

open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word errorType record messageSize message)
open BtcLean.Impl.Btcd.RiscV (Word Memory store64 storeLE readLE)

private def vm : Word := 0x4000000
private def pair : Word := vm + 0x10000
private def mainStack : Word := vm + 0x20000
private def altStack : Word := vm + 0x30000
private def payload : Word := vm + 0x40000
private def discarded : Word := vm + 0x50000
private def failure : Word := vm + 0x60000

-- All three file-backed segments have the same address minus offset.
-- The zero-filled suffix includes the live opcode pointer and barrier.
private def initial (file : ByteArray) (base slot table : Word) (limit : Nat)
    (index op : Word) : Memory :=
  let image : Memory := fun p =>
    if base ≤ p && p.toNat < limit then file[(p - base).toNat]!.toBitVec
    else 0
  let m := store64 image slot table
  let m := store64 (store64 (store64 m 0x2008 0x3000) 0x2010 3) 0x2018 3
  let m := store64 (store64 (store64 m 0x3000 0x4000) 0x3008 0x4100) 0x3010 0x4200
  -- Give the other inputs a one-byte script to distinguish the selected index.
  let m := ([0, 1, 2] : List Word).foldl (fun heap i =>
    let a := 0x4028 + 256 * i
    if i == index then heap
    else store64 (store64 (store64 heap a 0x1100) (a + 8) 1) (a + 16) 1) m
  let m := store64 (store64 m 0x6010 0x7000) 0x8000 0x5000
  storeLE 1 m 0x1000 op

private def boxed (m : Memory) (a code : Word) (message : String) : Bool :=
  let bytes := message.toUTF8
  let data := readLE m (a + 8) 8
  readLE m a 8 == code && readLE m (a + 16) 8 == word bytes.size &&
    (List.range bytes.size).all fun i => m (data + word i) == bytes[i]!.toBitVec

private def dropped (m : Memory) (a : Word) : Bool :=
  boxed m a 28 "attempt to drop fewer than one item from stack"

private def rejected (m : Memory) (a : Word) : Bool :=
  boxed m a 10 "false stack entry at end of script execution"

-- Both scripts start with a push of OP_NOP as data. The first
-- scanner must stop at the live OP_NOP before the truncated length.
-- The second scanner must reach that length and report error 27.
private inductive Decline where
  | nonPush
  | truncated

private def Decline.script : Decline → List UInt8
  | .nonPush => [0x4c, 1, 0x61, 0x61, 0x4d]
  | .truncated => [0x4c, 1, 0x61, 0x4d]

-- Count the engine allocation and constructor error copy on both paths.
-- The malformed path also concatenates a message and boxes error 27.
private def Decline.calls : Decline → Nat
  | .nonPush => 2
  | .truncated => 4

private def notPushOnly (m : Memory) (a : Word) : Bool :=
  boxed m a 48 "pay to script hash is not push only"

private def truncated : String :=
  "opcode OP_PUSHDATA2 requires more bytes than the script has remaining"

-- Keep the length field separate from the bytes to predict the slice
-- start, length and residual capacity independently of the tokenizer.
private abbrev PushBytes := List UInt8 × List UInt8

private def pushScript (items : List PushBytes) : List UInt8 :=
  items.flatMap fun (encoding, bytes) => encoding ++ bytes

-- The constructor-only trials use a nonempty unlocking script.
-- The other trials continue into Execute with the returned engine.
private inductive Trial where
  | single (op : Word)
  | numberNops (op : Word) (count : Nat)
  | data (encoding bytes : List UInt8) (truth : Bool) (witness : Option Bool)
  | sequence (items : List PushBytes) (truth : Bool) (witness : Option Bool)
  | stackLimit
  | pushes (bytes : List UInt8)
  | decline (reason : Decline)
  | witness (present : Bool) (count : Nat)

-- Spend.PushExample selects input zero with all flags clear.
private def pushFixture : Trial :=
  .sequence [([1], [0]), ([76, 1], [1])] true none

-- A nonzero last payload would pass the ordinary final Boolean test.
private def depthItems : List PushBytes := List.replicate 1001 ([1], [1])

private def Trial.presence : Trial → Option Bool
  | .witness present _ => some present
  | .data _ _ _ present | .sequence _ _ present => present
  | _ => none

private def Trial.first : Trial → Word
  | .single op | .numberNops op _ => op
  | .data encoding _ _ _ => word (encoding.headD 0).toNat
  | .sequence items _ _ => word ((pushScript items).headD 0).toNat
  | .stackLimit => 1
  | .witness _ _ => 81
  | _ => 0

private def Trial.size : Trial → Word
  | .single _ => 1
  | .numberNops _ n | .witness _ n => word (n + 1)
  | .data encoding bytes _ _ => word (encoding.length + bytes.length)
  | .sequence items _ _ => word (pushScript items).length
  | .stackLimit => word (pushScript depthItems).length
  | .pushes bytes => word bytes.length
  | .decline _ => 23

-- The two binaries use the same Go types and different linked addresses.
private structure Image where
  opcodes : Word
  newObject : Word
  makeSlice : Word
  convT : Word
  engineType : Word
  pairType : Word
  byteType : Word
  byteSliceType : Word
  errorTable : Word
  errorType : Word
  limitMessage : Word
  depthMessage : Word
  witnessMessage : Word

private def tooMany (i : Image) (m : Memory) (a : Word) : Bool :=
  readLE m (a + 8) 8 == i.limitMessage && boxed m a 15 "exceeded max operation limit of 201"

private def stackOverflow (i : Image) (m : Memory) (a : Word) : Bool :=
  readLE m (a + 8) 8 == i.depthMessage && boxed m a 16 "combined stack size > max allowed 1000"

private def unexpected (i : Image) (m : Memory) (a : Word) : Bool :=
  readLE m (a + 8) 8 == i.witnessMessage &&
    boxed m a 63 "non-witness inputs cannot have a witness"

private def Image.isRuntime (i : Image) (pc : Word) : Bool :=
  pc == i.newObject || pc == i.makeSlice || pc == i.convT

private def runtime (i : Image) (m : Memory) (pc a b c : Word) (trial : Trial) (count : Nat) :
    Option (Word × Memory) := do
  if let .decline _ := trial then
    guard (pc == (if count == 0 then i.newObject else i.convT))
  match trial with
  | .data .. | .sequence .. | .stackLimit =>
    guard (pc == (if count < 2 then i.newObject else if count < 4 then i.makeSlice else i.convT))
  | _ => pure ()
  let op := trial.first
  let size := readLE m a 8
  if pc == i.newObject then
    if count == 0 then
      guard (a == i.engineType && size == 440)
      return (vm, m)
    guard (count == 1 && a == i.pairType && size == 48)
    return (pair, m)
  if pc == i.makeSlice then
    guard (b == 0)
    if count == 4 then
      guard (op != 0 && a == i.byteType && size == 1 && c == 9)
      return (payload, m)
    guard (a == i.byteSliceType && size == 24)
    if count == 2 then
      guard (c == 1003)
      return (mainStack, m)
    guard (count == 3 && c == 1000)
    return (altStack, m)
  guard (pc == i.convT && a == i.errorType &&
    a == readLE m (i.errorTable + 8) 8 && size == 24)
  let src := b
  let firstCopy := count == (if op == 0 then 4 else 5)
  let dest ← match trial with
    | .witness true _ | .data _ _ _ (some true) | .sequence _ _ (some true) => do
      guard (count == 4 && unexpected i m src)
      pure failure
    | .data _ _ truth _ | .sequence _ truth _ => do
      if count == 4 then
        guard (dropped m src)
        pure discarded
      else
        guard (!truth && count == 5 && rejected m src)
        pure failure
    | .stackLimit => do
      guard (count == 4 && stackOverflow i m src)
      pure failure
    | .numberNops _ 202 => do
      guard (firstCopy && tooMany i m src)
      pure failure
    | .decline reason => do
      if count == 2 then
        guard (reason.calls == 4 && readLE m (src + 8) 8 == payload && boxed m src 27 truncated)
        pure discarded
      else
        guard (count + 1 == reason.calls && notPushOnly m src)
        pure failure
    | _ => do
      guard (if firstCopy then dropped m src else op == 0 && count == 5 && rejected m src)
      pure (if firstCopy then discarded else failure)
  let m := ([0, 8, 16] : List Word).foldl
    (fun heap i => store64 heap (dest + i) (readLE m (src + i) 8)) m
  return (dest, m)

-- Check the four argument strings before returning their concatenation.
private def concat (trial : Trial) (count : Nat) (m : Memory) (buf : Word)
    (parts : List (Word × Word)) : Option Memory := do
  let .decline .truncated := trial | none
  guard (count == 1 && buf == 0 && messageSize parts == truncated.toUTF8.size)
  let bytes := message m parts
  guard (bytes == truncated.toUTF8.data.toList.map UInt8.toBitVec)
  return fun p => if h : (p - payload).toNat < bytes.length then
    bytes[(p - payload).toNat] else m p

private def declined (i : Image) (m : Memory) (reason : Decline) (calls : Nat)
    (a b c : Word) : Bool :=
  calls == reason.calls && a == 0 && b == i.errorTable && c == failure &&
    notPushOnly m failure && (calls == 2 || boxed m discarded 27 truncated)

private def header (m : Memory) (a data len cap : Word) : Bool :=
  readLE m a 8 == data && readLE m (a + 8) 8 == len && readLE m (a + 16) 8 == cap

-- Put an empty PUSHDATA1 and a direct push in the unlocking script.
-- Push two opcode bytes as data so the cursor must skip both of them.
private def unlocking : List UInt8 := [0x4c, 0, 2, 0x4e, 0x4d]

-- Both length fields start at odd addresses. The last direct push
-- consumes all 75 bytes, each of which would fail as a lone opcode.
private def locking : List UInt8 :=
  [0x4d, 1, 0, 0xff, 0x4e, 0, 0, 0, 0, 75] ++ List.replicate 75 0x4e

-- Each nonmatch fails a different comparison. The length-19 push
-- leaves a standalone OP_0 before OP_EQUAL and still parses.
private def template (first size last : UInt8) : List UInt8 :=
  [first, size] ++ List.replicate 20 0 ++ [last]

private def withPushes (m : Memory) (index : Word) (locking unlocking : List UInt8) : Memory :=
  let a := 0x4028 + 256 * index
  let m := store64 (store64 (store64 m a 0x1200) (a + 8) (word unlocking.length)) (a + 16) 8
  fun p =>
    if h : (p - 0x1000).toNat < locking.length then locking[(p - 0x1000).toNat].toBitVec
    else if h : (p - 0x1200).toNat < unlocking.length then unlocking[(p - 0x1200).toNat].toBitVec
    else m p

-- A nonempty witness points to a single empty element. The other
-- inputs have the opposite presence bit to expose a wrong input load.
private def withWitness (m : Memory) (index : Word) (present : Bool) (n : Nat) : Memory :=
  let m := ([0, 1, 2] : List Word).foldl (fun heap j =>
    if (index == j) == present then
      let a := 0x4040 + 256 * j
      store64 (store64 (store64 heap a 0x1500) (a + 8) 1) (a + 16) 1
    else heap) m
  fun p => if (p - 0x1001).toNat < n then 0x61 else m p

private def withData (m : Memory) (index : Word) (encoding bytes : List UInt8)
    (presence : Option Bool) : Memory :=
  let prior := match presence with
    | some present => withWitness m index present 0
    | none => m
  let script := (encoding ++ bytes).toArray
  fun p => if h : (p - 0x1000).toNat < script.size then script[(p - 0x1000).toNat].toBitVec
    else prior p

private def parsed (m : Memory) (a b c index flags : Word) (locking : List UInt8) : Bool :=
  let p2sh := flags.getLsbD 0 && BtcLean.Script.isPayToScriptHash locking
  a == vm && b == 0 && c == 0 && readLE m vm 4 == flags &&
    readLE m (vm + 82) 1 == (if p2sh then 1 else 0) &&
    (List.range locking.length).all (fun i => m (0x1000 + word i) == locking[i]!.toBitVec) &&
    (List.range unlocking.length).all (fun i => m (0x1200 + word i) == unlocking[i]!.toBitVec) &&
    header m (vm + 16) 0x3000 3 3 && readLE m (vm + 72) 8 == index &&
    header m (vm + 128) pair 2 2 && readLE m (vm + 152) 8 == 0 &&
    header m pair 0x1200 (word unlocking.length) 8 &&
    header m (pair + 24) 0x1000 (word locking.length) 96 &&
    header m (vm + 176) 0x1200 (word unlocking.length) 8 &&
    header m (vm + 288) mainStack 0 1003 && header m (vm + 320) altStack 0 1000

private def constructed (m : Memory) (a b c flags index len : Word) : Bool :=
  a == vm && b == 0 && c == 0 && readLE m vm 4 == flags &&
    header m (vm + 16) 0x3000 3 3 && readLE m (vm + 72) 8 == index &&
    header m (vm + 128) pair 2 2 && readLE m (vm + 152) 8 == 1 &&
    header m pair 0 0 0 && header m (pair + 24) 0x1000 len len &&
    header m (vm + 176) 0x1000 len len && header m (vm + 288) mainStack 0 1003 &&
    header m (vm + 320) altStack 0 1000

-- Observe Step after the stack check and before the index update.
-- The first byte pushes a number without incrementing the operation count.
private def advanced (i : Image) (m : Memory) (first : Word) (k : Nat) : Bool :=
  let op := if k == 0 then first.toNat.toUInt8 else 0x61
  readLE m (vm + 376) 8 == word k && readLE m (vm + 160) 8 == word k &&
    readLE m (vm + 204) 4 == word (k + 1) && readLE m (vm + 208) 4 == word k &&
    readLE m (vm + 216) 8 == record i.opcodes op && readLE m (vm + 248) 8 == 0 &&
    (first == 0 || (header m mainStack payload 1 9 && readLE m payload 1 == first - 80))

-- With an exact-capacity script and no suffix, both the tokenizer
-- and the pushed stack item must point to the original payload.
private def pushed (i : Image) (m : Memory) (encoding bytes : List UInt8) : Bool :=
  let data := 0x1000 + word encoding.length
  let n := word bytes.length
  let script := encoding ++ bytes
  readLE m (vm + 82) 1 == 0 && readLE m (vm + 152) 8 == 1 &&
    readLE m (vm + 160) 8 == 0 && readLE m (vm + 376) 8 == 0 &&
    readLE m (vm + 204) 4 == word script.length && readLE m (vm + 208) 4 == 0 &&
    readLE m (vm + 216) 8 == record i.opcodes (encoding.headD 0) &&
    header m (vm + 224) data n n && readLE m (vm + 248) 8 == 0 &&
    header m (vm + 288) mainStack 1 1003 && header m mainStack data n n &&
    (List.range script.length).all fun j => m (0x1000 + word j) == script[j]!.toBitVec

-- At each Step the tokenizer points to the newest item. At the public
-- return it still describes the last token, but PopBool removed one item.
private def pushState (i : Image) (m : Memory) (items : List PushBytes)
    (steps : Nat) (popped : Bool) : Bool := Id.run do
  unless 0 < steps && steps ≤ items.length do return false
  let depth := if popped then steps - 1 else steps
  let script := (pushScript items).toArray
  let mut cursor := 0
  for (encoding, bytes) in items.take steps, j in [:steps] do
    let start := cursor + encoding.length
    let data := 0x1000 + word start
    let len := word bytes.length
    let cap := word (script.size - start)
    if j < depth then
      unless header m (mainStack + word (24 * j)) data len cap do return false
    if j + 1 == steps then
      unless readLE m (vm + 208) 4 == word j &&
          readLE m (vm + 216) 8 == record i.opcodes (encoding.headD 0) &&
          header m (vm + 224) data len cap do return false
    cursor := start + bytes.length
  return readLE m (vm + 82) 1 == 0 && readLE m (vm + 152) 8 == (if popped then 2 else 1) &&
    readLE m (vm + 160) 8 == (if popped then 0 else word (steps - 1)) &&
    readLE m (vm + 204) 4 == word cursor && readLE m (vm + 248) 8 == 0 &&
    readLE m (vm + 376) 8 == 0 && header m (vm + 288) mainStack (word depth) 1003 &&
    header m (vm + 320) altStack 0 1000 &&
    (List.range script.size).all fun j => m (0x1000 + word j) == script[j]!.toBitVec

private def Trial.fuel : Trial → Nat
  | .numberNops _ n | .witness _ n => 1500 + 450 * n
  | .data _ bytes _ _ => 2000 + 20 * bytes.length
  | .stackLimit => 600000
  | .sequence items _ _ => 2000 + 500 * items.length + 20 * (pushScript items).length
  | _ => 1500

private def finished (i : Image) (m : Memory) (a b op len : Word) : Bool :=
  let last : UInt8 := if len > 1 then 0x61 else op.toNat.toUInt8
  readLE m (vm + 204) 4 == len && readLE m (vm + 208) 4 == len - 1 &&
    readLE m (vm + 216) 8 == record i.opcodes last &&
    readLE m (vm + 152) 8 == 2 && header m (vm + 288) mainStack 0 1003 &&
    header m (vm + 320) altStack 0 1000 && dropped m discarded &&
    if op == 0 then
      a == i.errorTable && b == failure && rejected m failure
    else
      a == 0 && b == 0 && readLE m payload 1 == op - 80

-- The last OP_NOP is read and counted but never passes the Step stack check.
-- Its opcode index stays at 202 and the initial push remains on the stack.
private def overLimit (i : Image) (m : Memory) (a b op : Word) : Bool :=
  advanced i m op 202 && readLE m (vm + 152) 8 == 1 && header m (vm + 176) 0x1000 203 203 &&
    header m (vm + 288) mainStack 1 1003 && header m (vm + 320) altStack 0 1000 &&
    (op != 0 || header m mainStack 0 0 0) &&
    a == i.errorTable && b == failure && tooMany i m failure

-- Data pushes need four constructor calls and the ignored DropN copy.
-- Only a false top requires the final conversion of ErrEvalFalse.
private def dataResult (i : Image) (m : Memory) (a b : Word) (truth : Bool) (calls : Nat) : Bool :=
  if truth then calls == 5 && a == 0 && b == 0
  else calls == 6 && a == i.errorTable && b == failure && rejected m failure

private def checkExecute (i : Image) (m : Memory) (a b index flags : Word)
    (trial : Trial) (calls steps : Nat) : IO Unit := do
  let op := trial.first
  if let .stackLimit := trial then
    unless steps == 1001 && calls == 5 && a == i.errorTable && b == failure &&
        stackOverflow i m failure && readLE m (vm + 72) 8 == index && readLE m vm 4 == flags &&
        pushState i m depthItems steps false do
      throw (IO.userError s!"Bad stack-size error after {steps} pushes on input {index}.")
    return
  if let .sequence items truth _ := trial then
    let result := dataResult i m a b truth calls
    unless steps == items.length && pushState i m items steps true && dropped m discarded &&
        readLE m (vm + 72) 8 == index && readLE m vm 4 == flags && result do
      throw (IO.userError s!"Bad final stack or verdict for {steps} pushes on input {index}.")
    return
  if let .data encoding bytes truth _ := trial then
    let result := dataResult i m a b truth calls
    unless steps == 1 && readLE m (vm + 152) 8 == 2 && dropped m discarded &&
        header m (vm + 288) mainStack 0 1003 && header m (vm + 320) altStack 0 1000 && result do
      throw (IO.userError s!"Bad Execute for push {encoding}, {bytes.length} bytes, {calls} calls.")
    return
  if let .numberNops _ 202 := trial then
    unless steps == 202 && calls == (if op == 0 then 5 else 6) && overLimit i m a b op do
      throw (IO.userError s!"Bad operation limit error for {op} after {steps} successful steps.")
    return
  if let .numberNops _ n := trial then
    unless steps == n + 1 do throw (IO.userError s!"Observed {steps} of {n + 1} tokens.")
  unless calls == 6 && finished i m a b op trial.size do
    throw (IO.userError s!"Bad Execute for {op}, len {trial.size}, {index}, {flags}.")

-- Compare the populated intervals with the initialized replay. Other
-- ELF bytes are unconstrained. Include the descriptor and message used
-- by the ignored DropN conversion and the final false-stack error.
private def checkWitness (arch script : String) (count : Nat) (entry regs : Nat → Word)
    (m : Memory) (parts : List BtcLean.Impl.ISA.RV64.EngineWitness.Segment) : IO Unit := do
  for j in [:count] do
    unless entry j == regs j do
      throw (IO.userError s!"{arch} {script} fixture disagrees at register {j}.")
  for seg in parts do
    for i in [:seg.size] do
      let a := seg.start + word i
      unless m a == seg.byte i do
        throw (IO.userError s!"{arch} {script} fixture disagrees at {a}.")
  IO.println s!"{arch} {script} fixture matched the replay registers and all populated intervals."

namespace RV64

open BtcLean.Impl.Btcd.RiscV (State)
open BtcLean.Impl.ISA.RV64 (Replay)

private def image : Image where
  opcodes := btcdRV64OpcodesBase
  newObject := btcdRV64NewObjectBase
  makeSlice := btcdRV64MakeSliceBase
  convT := btcdRV64ConvTBase
  engineType := btcdRV64EngineTypeBase
  pairType := btcdRV64ScriptPairTypeBase
  byteType := btcdRV64ByteTypeBase
  byteSliceType := btcdRV64ByteSliceTypeBase
  errorTable := btcdRV64ErrorITabBase
  errorType := errorType btcdRV64ErrorITab
  limitMessage := 0x5a5886
  depthMessage := 0x5a8a0e
  witnessMessage := 0x5aa906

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

private def loaded (file : ByteArray) (index op : Word) : Memory :=
  initial file 0x10000 btcdRV64Slot btcdRV64OpcodesBase (0xa10000 + 420544) index op

-- Reserve disjoint 64 KiB windows in initially zero memory. Poison
-- caller-saved registers so a stale argument cannot survive by accident.
private def response (s : State) (ptr : Word) (heap : Memory) : State :=
  let regs := fun j => match j with
    | 0 => 0
    | 2 | 3 | 4 | 27 => s.regs j
    | 10 => ptr
    | _ => 0xdead
  ⟨s.regs 1, regs, heap⟩

private def prepare (file : ByteArray) (index flags : Word) (trial : Trial) : State :=
  let op := trial.first
  let s : State :=
    ⟨btcdRV64NewEngineBase, entry index flags, loaded file index op⟩
  let cap := match trial with | .pushes _ | .decline _ => 96 | _ => trial.size
  let r := s.regs
  let regs := fun j => if j == 11 then trial.size else if j == 12 then cap else r j
  let mem := match trial with
    | .single _ => s.mem
    | .data encoding bytes _ present => withData s.mem index encoding bytes present
    | .stackLimit => withData s.mem index (pushScript depthItems) [] none
    | .sequence items _ present => withData s.mem index (pushScript items) [] present
    | .witness present n => withWitness s.mem index present n
    | .numberNops _ n => fun p => if (p - 0x1001).toNat < n then 0x61 else s.mem p
    | .pushes locking => withPushes s.mem index locking unlocking
    | .decline why => withPushes s.mem index (template 0xa9 20 0x87) why.script
  { s with regs, mem }

private def checkFixtures (file : ByteArray) (arch : String) : IO Unit := do
  let pos := prepare file 0 0 (.single 81)
  checkWitness arch "OP_1" 32 pos.regs BtcLean.Impl.ISA.RV64.EngineWitness.regs pos.mem
    BtcLean.Impl.ISA.RV64.EngineWitness.parts
  let neg := prepare file 0 0 (.numberNops 0 1)
  checkWitness arch "OP_0 OP_NOP" 32 neg.regs BtcLean.Impl.ISA.RV64.EngineWitness.ZeroNop.regs
    neg.mem BtcLean.Impl.ISA.RV64.EngineWitness.ZeroNop.parts
  let pushes := prepare file 0 0 pushFixture
  checkWitness arch "two-push" 32 pushes.regs BtcLean.Impl.ISA.RV64.EngineWitness.Push.regs
    pushes.mem BtcLean.Impl.ISA.RV64.EngineWitness.Push.parts

private def run (file : ByteArray) (index flags : Word) (trial : Trial) : IO Unit := do
  let op := trial.first
  let mut current := Replay.start (prepare file index flags trial)
  let mut execute := false
  let mut sawHelper := false
  let mut calls := 0
  let mut steps := 0
  for _ in [:trial.fuel] do
    let s := current.state
    if let some present := trial.presence then
      if s.pc == btcdRV64BuildWitnessProgramBase then
        unless !sawHelper && calls == 4 && s.regs 10 == vm &&
            s.regs 14 == 0x1000 && s.regs 15 == trial.size &&
            (s.regs 17 &&& 255) == (if present then 1 else 0) do
          throw (IO.userError s!"Wrong witness argument for input {index}.")
        sawHelper := true
    if s.pc == btcdRV64EngineStepBase + 214 then
      if let .stackLimit := trial then
        steps := steps + 1
        if steps ≥ 1000 then
          unless execute && calls == 4 && pushState image s.mem depthItems steps false do
            throw (IO.userError s!"Wrong state before stack check at depth {steps}.")
    if s.pc == btcdRV64EngineStepBase + 240 then
      if let .stackLimit := trial then
        if steps > 1000 then throw (IO.userError "Unexpected success at excessive depth.")
      if let .numberNops _ _ := trial then
        unless advanced image s.mem op steps do
          throw (IO.userError s!"Incorrect counters after {steps} NOPs.")
        steps := steps + 1
      if let .sequence items _ _ := trial then
        unless execute && calls == 4 && pushState image s.mem items (steps + 1) false do
          throw (IO.userError s!"Wrong cursor or stack after push {steps + 1} on input {index}.")
        steps := steps + 1
      if let .data encoding bytes _ _ := trial then
        unless execute && calls == 4 && pushed image s.mem encoding bytes do
          throw (IO.userError s!"Bad data push {encoding}, {bytes.length} bytes.")
        steps := steps + 1
    if s.pc == btcdRV64ConcatString4Base then
      let parts := BtcLean.Impl.ISA.RV64.Next.strings s.regs
      let some heap := concat trial calls s.mem (s.regs 10) parts
        | throw (IO.userError s!"Bad concatstring4 request at call {calls}.")
      calls := calls + 1
      let reply := response s payload heap
      let regs := fun j => if j == 11 then word (messageSize parts) else reply.regs j
      current := .start { reply with regs }
    else if image.isRuntime s.pc then
      let some (ptr, heap) :=
          runtime image s.mem s.pc (s.regs 10) (s.regs 11) (s.regs 12) trial calls
        | throw (IO.userError s!"Unexpected call {calls} at {s.pc}, link {s.regs 1}.")
      calls := calls + 1
      current := .start (response s ptr heap)
    else
      let some after := current.next | throw (IO.userError s!"No instruction at {s.pc}.")
      if after.pc != 0x5000 then
        current := after
        continue
      let next := after.state
      unless readLE s.mem s.pc 4 == 0x8067 && next.regs 2 == 0x8000 &&
          readLE next.mem 0x8000 8 == 0x5000 && next.regs 27 == 0x6000 do
        throw (IO.userError s!"Bad return from {s.pc}.")
      if let some present := trial.presence then
        unless sawHelper do throw (IO.userError "Skipped witness helper.")
        if present then
          unless !execute && calls == 5 && next.regs 10 == 0 && next.regs 11 == image.errorTable &&
              next.regs 12 == failure && unexpected image next.mem failure do
            throw (IO.userError s!"Incorrect unexpected witness rejection for input {index}.")
          return
      if let .decline why := trial then
        unless declined image next.mem why calls (next.regs 10) (next.regs 11) (next.regs 12) do
          throw (IO.userError s!"Unexpected P2SH rejection for {index}, {why.script}.")
        return
      if let .pushes locking := trial then
        unless calls == 4 &&
            parsed next.mem (next.regs 10) (next.regs 11) (next.regs 12) index flags locking do
          throw (IO.userError s!"Unexpected parsed scripts for {index}, {flags}, {locking}.")
        return
      if execute then
        checkExecute image next.mem (next.regs 10) (next.regs 11) index flags trial calls steps
        return
      unless calls == 4 &&
          constructed next.mem (next.regs 10) (next.regs 11) (next.regs 12) flags index
            trial.size do
        throw (IO.userError s!"Bad NewEngine for {op}, len {trial.size}, {index}, {flags}.")
      execute := true
      let regs := fun j => if j == 1 then 0x5000 else next.regs j
      current := .start ⟨btcdRV64ExecuteBase, regs, next.mem⟩
  throw (IO.userError s!"Execution did not return at {current.pc}.")

end RV64

namespace AMD64

open BtcLean.Impl.ISA.X86 (State Replay firstDecode parcels)

private def image : Image where
  opcodes := btcdAMD64OpcodesBase
  newObject := btcdAMD64NewObjectBase
  makeSlice := btcdAMD64MakeSliceBase
  convT := btcdAMD64ConvTBase
  engineType := btcdAMD64EngineTypeBase
  pairType := btcdAMD64ScriptPairTypeBase
  byteType := btcdAMD64ByteTypeBase
  byteSliceType := btcdAMD64ByteSliceTypeBase
  errorTable := btcdAMD64ErrorITabBase
  errorType := errorType btcdAMD64ErrorITab
  limitMessage := 0xacd11f
  depthMessage := 0xad0283
  witnessMessage := 0xad21c8

private def entry (index flags : Word) : Nat → Word
  | 0 => 0x1000
  | 1 | 3 => 1
  | 4 => 0x8000
  | 5 => 0x7318
  | 6 => index
  | 7 => 0x2000
  | 8 => flags
  | 14 => 0x6000
  | _ => 0

private def loaded (file : ByteArray) (index op : Word) : Memory :=
  initial file 0x400000 btcdAMD64Slot btcdAMD64OpcodesBase (0xf4a000 + 420672) index op

-- Reserve disjoint 64 KiB windows in initially zero memory. Poison
-- caller-saved registers so a stale argument cannot survive by accident.
private def response (s : State) (ptr : Word) (heap : Memory) : State :=
  let regs := fun j => match j with
    | 0 => ptr
    | 4 => s.regs 4 + 8
    | 5 | 14 | 46 | 47 => s.regs j
    | _ => 0xdead
  ⟨readLE s.mem (s.regs 4) 8, regs, .unknown, heap, s.fsBase⟩

private def prepare (file : ByteArray) (index flags : Word) (trial : Trial) : State :=
  let op := trial.first
  let s : State :=
    ⟨btcdAMD64NewEngineBase, entry index flags, .unknown, loaded file index op, 0⟩
  let cap := match trial with | .pushes _ | .decline _ => 96 | _ => trial.size
  let r := s.regs
  let regs := fun j => if j == 3 then trial.size else if j == 1 then cap else r j
  let mem := match trial with
    | .single _ => s.mem
    | .data encoding bytes _ present => withData s.mem index encoding bytes present
    | .stackLimit => withData s.mem index (pushScript depthItems) [] none
    | .sequence items _ present => withData s.mem index (pushScript items) [] present
    | .witness present n => withWitness s.mem index present n
    | .numberNops _ n => fun p => if (p - 0x1001).toNat < n then 0x61 else s.mem p
    | .pushes locking => withPushes s.mem index locking unlocking
    | .decline why => withPushes s.mem index (template 0xa9 20 0x87) why.script
  { s with regs, mem }

private def checkFixtures (file : ByteArray) (arch : String) : IO Unit := do
  let pos := prepare file 0 0 (.single 81)
  checkWitness arch "OP_1" 48 pos.regs BtcLean.Impl.ISA.X86.EngineWitness.regs pos.mem
    BtcLean.Impl.ISA.X86.EngineWitness.parts
  let neg := prepare file 0 0 (.numberNops 0 1)
  checkWitness arch "OP_0 OP_NOP" 48 neg.regs BtcLean.Impl.ISA.X86.EngineWitness.ZeroNop.regs
    neg.mem BtcLean.Impl.ISA.X86.EngineWitness.ZeroNop.parts
  let pushes := prepare file 0 0 pushFixture
  checkWitness arch "two-push" 48 pushes.regs BtcLean.Impl.ISA.X86.EngineWitness.Push.regs
    pushes.mem BtcLean.Impl.ISA.X86.EngineWitness.Push.parts

private def run (file : ByteArray) (index flags : Word) (trial : Trial) : IO Unit := do
  let op := trial.first
  let mut current := Replay.start (prepare file index flags trial)
  let mut execute := false
  let mut sawHelper := false
  let mut calls := 0
  let mut steps := 0
  for _ in [:trial.fuel] do
    let s := current.state
    if let some present := trial.presence then
      if s.pc == btcdAMD64BuildWitnessProgramBase then
        unless !sawHelper && calls == 4 && s.regs 0 == vm &&
            s.regs 6 == 0x1000 && s.regs 8 == trial.size &&
            (s.regs 10 &&& 255) == (if present then 1 else 0) do
          throw (IO.userError s!"Wrong witness argument for input {index}.")
        sawHelper := true
    if s.pc == btcdAMD64EngineStepBase + 331 then
      if let .stackLimit := trial then
        steps := steps + 1
        if steps ≥ 1000 then
          unless execute && calls == 4 && pushState image s.mem depthItems steps false do
            throw (IO.userError s!"Wrong state before stack check at depth {steps}.")
    if s.pc == btcdAMD64EngineStepBase + 376 then
      if let .stackLimit := trial then
        if steps > 1000 then throw (IO.userError "Unexpected success at excessive depth.")
      if let .numberNops _ _ := trial then
        unless advanced image s.mem op steps do
          throw (IO.userError s!"Incorrect counters after {steps} NOPs.")
        steps := steps + 1
      if let .sequence items _ _ := trial then
        unless execute && calls == 4 && pushState image s.mem items (steps + 1) false do
          throw (IO.userError s!"Wrong cursor or stack after push {steps + 1} on input {index}.")
        steps := steps + 1
      if let .data encoding bytes _ _ := trial then
        unless execute && calls == 4 && pushed image s.mem encoding bytes do
          throw (IO.userError s!"Bad data push {encoding}, {bytes.length} bytes.")
        steps := steps + 1
    if s.pc == btcdAMD64ConcatString4Base then
      let parts := BtcLean.Impl.ISA.X86.Next.strings s.regs
      let some heap := concat trial calls s.mem (s.regs 0) parts
        | throw (IO.userError s!"Bad concatstring4 request at call {calls}.")
      calls := calls + 1
      let reply := response s payload heap
      let regs := fun j => if j == 3 then word (messageSize parts) else reply.regs j
      current := .start { reply with regs }
    else if image.isRuntime s.pc then
      let some (ptr, heap) :=
          runtime image s.mem s.pc (s.regs 0) (s.regs 3) (s.regs 1) trial calls
        | throw (IO.userError s!"Unexpected call {calls} at {s.pc}, at SP {s.regs 4}.")
      calls := calls + 1
      current := .start (response s ptr heap)
    else
      let some after := current.next | throw (IO.userError s!"No instruction at {s.pc}.")
      if after.pc != 0x5000 then
        current := after
        continue
      let next := after.state
      unless firstDecode (parcels s.mem s.pc) 15 == some (.ret, 1) && next.regs 4 == 0x8008 &&
          next.regs 5 == 0x7318 && next.regs 46 == 0 && next.regs 47 == 0 &&
          readLE next.mem 0x8000 8 == 0x5000 && next.regs 14 == 0x6000 do
        throw (IO.userError s!"Bad return from {s.pc}.")
      if let some present := trial.presence then
        unless sawHelper do throw (IO.userError "Skipped witness helper.")
        if present then
          unless !execute && calls == 5 && next.regs 0 == 0 && next.regs 3 == image.errorTable &&
              next.regs 1 == failure && unexpected image next.mem failure do
            throw (IO.userError s!"Incorrect unexpected witness rejection for input {index}.")
          return
      if let .decline why := trial then
        unless declined image next.mem why calls (next.regs 0) (next.regs 3) (next.regs 1) do
          throw (IO.userError s!"Unexpected P2SH rejection for {index}, {why.script}.")
        return
      if let .pushes locking := trial then
        unless calls == 4 &&
            parsed next.mem (next.regs 0) (next.regs 3) (next.regs 1) index flags locking do
          throw (IO.userError s!"Unexpected parsed scripts for {index}, {flags}, {locking}.")
        return
      if execute then
        checkExecute image next.mem (next.regs 0) (next.regs 3) index flags trial calls steps
        return
      unless calls == 4 &&
          constructed next.mem (next.regs 0) (next.regs 3) (next.regs 1) flags index
            trial.size do
        throw (IO.userError s!"Bad NewEngine for {op}, len {trial.size}, {index}, {flags}.")
      execute := true
      let regs := fun j => if j == 4 then 0x8000 else next.regs j
      current := .start ⟨btcdAMD64ExecuteBase, regs, .unknown, next.mem, next.fsBase⟩
  throw (IO.userError s!"Execution did not return at {current.pc}.")

end AMD64

end EngineCheck

/-- Replay all seventeen constants with and without P2SH and each input position. -/
def main (args : List String) : IO Unit := do
  let [cache] := args | throw (IO.userError "Expected the ISA cache directory.")
  for (arch, path, run) in [("RV64", "btcd-riscv64", EngineCheck.RV64.run),
      ("x86-64", "btcd-amd64", EngineCheck.AMD64.run)] do
    let file ← IO.FS.readBinFile (System.FilePath.mk cache / path)
    if arch == "RV64" then
      EngineCheck.RV64.checkFixtures file arch
    else
      EngineCheck.AMD64.checkFixtures file arch
    run file 1 0 .stackLimit
    IO.println s!"{arch} btcd rejected push 1,001 with error 16 and all 1,001 items intact."
    run file 0 0 EngineCheck.pushFixture
    IO.println s!"{arch} btcd accepted the two-push fixture at depth one."
    for index in [0, 1, 2] do
      for present in [false, true] do
        for n in [0, 3, 22] do
          run file index 4097 (.witness present n)
    IO.println s!"{arch} btcd checked 18 witness-present and witness-absent runs."
    for index in [0, 1, 2] do
      for flags in [0, 1] do
        for n in [:17] do
          let op := if n == 0 then 0 else 80 + n
          run file index flags (.single (BitVec.ofNat 64 op))
    IO.println s!"{arch} btcd matched 102 NewEngine and Execute pairs with six runtime calls each."
    for index in [0, 1, 2] do
      for flags in [0, 1] do
        run file index flags (.numberNops 0 1)
    IO.println s!"{arch} btcd rejected OP_0 OP_NOP in six NewEngine and Execute pairs."
    for n in [22, 201] do
      run file 1 1 (.numberNops 0 n)
    IO.println s!"{arch} btcd checked every Step after OP_0 with 22 and 201 NOPs."
    for (value, count) in [(1, 3), (9, 22), (16, 201)] do
      run file 1 1 (.numberNops (BitVec.ofNat 64 (80 + value)) count)
    IO.println s!"{arch} btcd retained OP_1, OP_9 and OP_16 through 3, 22 and 201 NOPs."
    for op in [0, 96] do
      run file 1 1 (.numberNops op 202)
    IO.println s!"{arch} btcd returned ErrTooManyOperations at NOP 202 after OP_0 and OP_16."
    for index in [0, 1, 2] do
      run file index 0 (.pushes EngineCheck.locking)
    IO.println s!"{arch} btcd constructed three engines with direct and prefixed pushes."
    for index in [0, 1, 2] do
      for flags in [0, 1] do
        for candidate in [EngineCheck.template 0xa9 20 0x87, EngineCheck.template 0x76 20 0x87,
            EngineCheck.template 0xa9 19 0x87, EngineCheck.template 0xa9 20 0x88] do
          run file index flags (.pushes candidate)
    IO.println s!"{arch} btcd checked 24 P2SH markers for matching and nonmatching scripts."
    for index in [0, 1, 2] do
      run file index 1 (.decline .nonPush)
      run file index 1 (.decline .truncated)
    IO.println s!"{arch} btcd rejected six P2SH inputs with the expected error copies."
    -- Both 23-byte cases exercise the P2SH length check before execution.
    let pushes : List (List UInt8 × List UInt8 × Bool) :=
      [([1], [0], false), ([1], [128], false), ([1], [1], true), ([2], [128, 0], true),
        ([2], [0, 128], false), ([76, 2], [0, 3], true), ([24], List.replicate 24 1, true),
        ([77, 20, 0], List.replicate 20 0, false), ([78, 3, 0, 0, 0], [0, 4, 128], true),
        ([78, 8, 2, 0, 0], List.replicate 519 0 ++ [128], false),
        ([22], List.replicate 21 0 ++ [0x87], true),
        ([75], List.replicate 74 0 ++ [1], true)]
    for (encoding, bytes, truth) in pushes do
      run file 1 1 (.data encoding bytes truth none)
      for present in [false, true] do
        run file 1 4097 (.data encoding bytes truth (some present))
    IO.println s!"{arch} btcd checked {pushes.length} data pushes in all three witness modes."
    -- The first two sequences differ only at the last item. The third ends
    -- in positive zero. The last spans 23 bytes and ends with a true item.
    let sequences : List (BitVec 64 × List EngineCheck.PushBytes × Bool) :=
      [(0, [([2], [0x4e, 0x61]), ([76, 1], [128]), ([77, 2, 0], [0, 1])], true),
       (1, [([2], [0x4e, 0x61]), ([76, 1], [128]), ([77, 2, 0], [0, 128])], false),
       (2, [([78, 1, 0, 0, 0], [1]), ([2], [0, 0])], false),
       (2, [([2], [0x4e, 0x61]), ([77, 2, 0], [0, 0]), ([78, 2, 0, 0, 0], [0, 128]),
          ([76, 6], [0, 0, 0, 128, 0, 128])], true)]
    for (index, items, truth) in sequences do
      let some (_, last) := items.getLast? | throw (IO.userError "Missing final push.")
      unless BtcLean.Script.castToBool last == truth do
        throw (IO.userError "Wrong expected value for the final push.")
      run file index 1 (.sequence items truth none)
      for present in [false, true] do
        run file index 4097 (.sequence items truth (some present))
    IO.println s!"{arch} btcd checked {sequences.length} push sequences in all three witness modes."
