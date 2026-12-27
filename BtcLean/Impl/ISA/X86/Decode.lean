import BtcLean.Impl.ISA.X86.Instruction

/-!
  # Decoding a bounded x86-64 instruction from bytes

  Each field consumes bytes from the actual symbol. Neither an external
  instruction length nor a listing is an input. The decoder supports only
  the long-mode forms used here and fails on unsupported prefixes,
  addressing modes, opcode extensions and truncated immediates.

  Checked claims:
  * Each successful decode uses a complete in-bounds slice of one to 15 bytes.
-/

namespace BtcLean.Impl.ISA.X86

private abbrev Parser := StateT (List (BitVec 8)) Option

private def byte : Parser Nat
  | [] => none
  | x :: xs => some (x.toNat, xs)

private def little : Nat → Parser Nat
  | 0 => pure 0
  | n + 1 => do
    let lo ← byte
    return lo + 256 * (← little n)

private def signed (width : Nat) : Parser (BitVec 64) := do
  return (BitVec.ofNat (8 * width) (← little width)).signExtend 64

private def extend (r : Nat) (high : Bool) : Nat := if high then r + 8 else r

private def address (fs : Bool) (rex mode rm : Nat) : Parser Operand := do
  let b := rex.testBit 0
  if mode == 3 then
    guard (!fs)
    return .reg (extend rm b)
  let mut base := some (extend rm b)
  let mut index := none
  let mut shift := 0
  if rm == 4 then
    let sib ← byte
    shift := sib / 64
    let i := extend (sib / 8 % 8) (rex.testBit 1)
    if i != 4 then index := some i
    base := if mode == 0 && sib % 8 == 5 then none else some (extend (sib % 8) b)
  else if mode == 0 && rm == 5 then
    guard (!fs)
    return .rip (← signed 4)
  let disp ← if mode == 1 then signed 1
    else if mode == 2 || base.isNone then signed 4 else pure 0
  return .mem fs base index shift disp

private def modRM (fs : Bool) (rex : Nat) : Parser (Nat × Operand) := do
  let m ← byte
  let src ← address fs rex (m / 64) (m % 8)
  return (m / 8 % 8, src)

private def escape (rex : Nat) : Parser Instruction := do
  let code ← byte
  if code / 16 == 8 then return .jcc (code % 16) (← signed 4).toInt
  let (group, operand) ← modRM false rex
  let r := extend group (rex.testBit 2)
  match code with
  | 0x92 | 0x93 | 0x94 | 0x95 | 0x96 | 0x97 | 0x9c | 0x9d | 0x9e | 0x9f =>
    match operand with
    | .reg d => guard (rex != 0 || d < 4)
    | .mem .. => pure ()
    | _ => failure
    return .setcc (code % 16) operand
  | 0x10 =>
    let .mem .. := operand | failure
    return .movdqu r operand
  | 0x17 =>
    guard (rex == 0)
    let .mem .. := operand | failure
    return .movhps operand r
  | 0x11 | 0x29 =>
    let .mem .. := operand | failure
    return if code == 0x29 then .movaps operand r else .movups operand r
  | 0xb6 | 0xb7 =>
    if let .reg i := operand then guard (code == 0xb7 || rex != 0 || i < 4)
    return .movzx (if code == 0xb6 then 1 else 2) r operand
  | 0x1f =>
    guard (group == 0)
    return .nop
  | 0x44 =>
    -- The equality handler uses a 64-bit register-to-register CMOVE.
    guard (rex.testBit 3)
    let .reg src := operand | failure
    return .cmov 4 r (.reg src)
  | 0x42 | 0x43 | 0x45 | 0x46 | 0x47 | 0x48 | 0x4c | 0x4d | 0x4f =>
    -- EvalScript selects 32-bit registers by inequality and by signed order.
    -- The signature cache takes the larger of two unsigned counts.
    if rex == 0 && (code == 0x42 || code == 0x45 || code == 0x4d) then
      let .reg src := operand | failure
      return .cmov32 (code % 16) r src
    if rex == 0 && code == 0x47 then
      let .reg src := operand | failure
      return .cmova32 r src
    guard (rex.testBit 3)
    return .cmov (code % 16) r operand
  | 0xaf =>
    guard (rex.testBit 3)
    let .reg src := operand | failure
    return .imul r src
  | 0xa3 =>
    let .reg base := operand | failure
    if rex == 0 then return .btReg32 base r
    guard (rex.testBit 3)
    return .btReg base r
  | 0xba =>
    guard (group == 4)
    let .reg r := operand | failure
    return .bt r ((← byte) % (if rex.testBit 3 then 64 else 32))
  | _ => failure

private def regular (fs : Bool) (rex code : Nat) : Parser Instruction := do
  let wide := rex.testBit 3
  let (group, operand) ← modRM fs rex
  let r := extend group (rex.testBit 2)
  match code with
  | 0x08 =>
    let .reg d := operand | failure
    guard (rex != 0 || (d < 4 && r < 4))
    return .orByte d r
  | 0x09 =>
    match operand with
    | .reg d => return .bor wide d r
    | .mem .. => return .borStore wide operand r
    | _ => failure
  | 0x88 =>
    -- Without REX, encodings 4 through 7 denote the legacy high bytes.
    guard (rex != 0 || r < 4)
    let .mem .. := operand | failure
    return .storeByte operand r
  | 0x89 => return .mov wide operand (.reg r)
  | 0x8b => return .mov wide (.reg r) operand
  | 0x63 =>
    guard wide
    return .movsxd r operand
  | 0x8d =>
    match operand with
    | .mem .. | .rip .. => return .lea wide r operand
    | _ => failure
  | 0x84 =>
    -- Without REX, the top four encodings name high bytes, outside this fragment.
    if rex == 0 then
      guard (r < 4)
      if let .reg i := operand then guard (i < 4)
    return .testByte operand r
  | 0x85 => return .test wide operand (.reg r)
  | 0x3b => return .cmp wide (.reg r) operand
  | 0x39 => return .cmp wide operand (.reg r)
  | 0x38 =>
    -- Without REX, only AL, CL, DL and BL name low register bytes.
    guard (rex == 0 && r < 4)
    let .mem .. := operand | failure
    return .cmpByteReg operand r
  | 0x3a =>
    guard (rex != 0 || r < 4)
    let .mem .. := operand | failure
    return .cmpRegByte r operand
  | 0x69 =>
    guard (rex == 0)
    let .reg _ := operand | failure
    return .imulImm false r operand (← signed 4)
  | 0x6b =>
    guard wide
    return .imulImm true r operand (← signed 1)
  | 0x21 => return .band wide operand (.reg r)
  | 0x23 =>
    let .mem .. := operand | failure
    return .band wide (.reg r) operand
  | 0x29 => return .sub wide operand (.reg r)
  | 0x19 =>
    let .reg d := operand | failure
    -- The witness program check only widens the carry to a doubleword.
    if !wide then
      guard (rex == 0 && d == r)
      return .sbb32 d r
    return .sbb d r
  | 0x31 => return .xor wide operand (.reg r)
  | 0x33 => return .xor wide (.reg r) operand
  | 0x01 => return .add wide operand (.reg r)
  | 0x03 => return .add wide (.reg r) operand
  | 0x2b => return .sub wide (.reg r) operand
  | 0x80 =>
    if group == 0 then
      let .mem .. := operand | failure
      return .addImmByte operand (BitVec.ofNat 8 (← byte))
    guard (group == 7)
    if let .reg i := operand then guard (rex != 0 || i < 4)
    return .cmpByte operand (BitVec.ofNat 8 (← byte))
  | 0x81 | 0x83 =>
    let imm := Operand.imm (← signed (if code == 0x83 then 1 else 4))
    match group with
    | 0 => return .add wide operand imm
    | 1 =>
      let (.reg d, .imm v) := (operand, imm) | failure
      return .borImm wide d v
    | 4 => return .band wide operand imm
    | 5 => return .sub wide operand imm
    | 6 => return .xor wide operand imm
    | 7 => return .cmp wide operand imm
    | _ => failure
  | 0xd2 =>
    guard (group == 0)
    let .reg d := operand | failure
    guard (rex != 0 || d < 4)
    return .rolCl d
  | 0xd3 =>
    let .reg d := operand | failure
    if !wide then
      guard (group == 4)
      return .shl32Cl d
    guard (group == 4 || (rex == 0x48 && group == 5))
    return if group == 4 then .shlCl d else .shrCl d
  | 0xd1 =>
    guard (group == 5)
    let .reg d := operand | failure
    -- The method grow of bytes.Buffer halves the capacity of its slice in R8.
    if rex == 0x49 then return .shr operand 1
    guard (rex == 0)
    return .shrOne32 d
  | 0xc1 =>
    let n ← byte
    if !wide then
      -- EvalScript extracts bits 14 and 31. The number encoder shifts a byte to its sign.
      -- The signature cache finds the byte that holds a mark.
      let .reg d := operand | failure
      if group == 5 && n == 3 then return .shr32 d n
      guard (rex == 0)
      if group == 5 && (n == 4 || n == 14 || n == 31) then return .shr32 d n
      guard (group == 4 && n == 7)
      return .shl32 d n
    let n := n % 64
    match group with
    | 4 => return .shl operand n
    | 5 => return .shr operand n
    | 7 => return .sar operand n
    | _ => failure
  | 0xc6 | 0xf6 =>
    guard (group == 0)
    if let .reg i := operand then
      guard (code == 0xf6)
      let high := rex == 0 && 4 ≤ i
      return .testRegMask (if high then i - 4 else i) high (BitVec.ofNat 8 (← byte))
    let .mem .. := operand | failure
    let imm := BitVec.ofNat 8 (← byte)
    return if code == 0xc6 then .storeImmByte operand imm else .testMask operand imm
  | 0xc7 =>
    guard (group == 0)
    return .mov wide operand (.imm (← signed 4))
  | 0xf7 =>
    if group == 0 then return .test wide operand (.imm (← signed 4))
    if group == 2 then
      let .reg d := operand | failure
      if wide then return .notReg d
      -- The 32-bit form complements the index of an element from the top. The
      -- signature cache complements a mask in EAX.
      guard (rex == 0 && (d == 0 || d == 6))
      return .not32 d
    guard (group == 3)
    return .neg wide operand
  | 0xff =>
    match group with
    | 0 => return .inc wide operand
    | 1 => return .dec wide operand
    | 4 =>
      match operand with
      | .reg target => return .jmpReg target
      | .mem .. | .rip .. => return .jmpMem operand
      | _ => failure
    | _ => failure
  | _ => failure

private def parseRemaining (first : Nat) : Parser Instruction := do
  if first == 0x66 then
    -- Accept the linked 16-bit forms, padded NOPs and selected XMM operations.
    let second ← byte
    if second == 0x90 then return .nop
    if second == 0x89 || second == 0x83 then
      let (group, a) ← modRM false 0
      let .mem .. := a | failure
      if second == 0x89 then return .storeWord a group
      guard (group == 7)
      return .cmpWord a ((← signed 1).truncate 16)
    if second == 0xc7 then
      let (group, a) ← modRM false 0
      let .mem .. := a | failure
      guard (group == 0)
      let low ← byte
      return .storeImmWord a (BitVec.ofNat 16 (low + 256 * (← byte)))
    if second == 0x85 then
      let (left, .reg right) ← modRM false 0 | failure
      return .testWord left right
    let cs := second == 0x2e
    let rex := if second / 16 == 4 then second else 0
    let lead ← if cs || rex != 0 then byte else pure second
    if rex != 0 && lead == 0x89 then
      -- REX.W would select a 64-bit store despite the operand-size prefix.
      guard (!rex.testBit 3)
      let (group, a) ← modRM false rex
      let .mem .. := a | failure
      return .storeWord a (extend group (rex.testBit 2))
    guard (lead == 0x0f)
    let opcode ← byte
    let (group, a) ← modRM false rex
    if rex == 0 && opcode == 0x1f && group == 0 then return .nop
    guard (!cs)
    -- The wire writers zero their deferred-call slots with the low half of X15.
    if rex == 0x44 && opcode == 0xd6 && group == 7 then
      let .mem false (some 4) none 0 disp := a | failure
      return .movqStack 15 disp
    -- OP_2ROT stores the headers that it moves through RAX.
    if rex == 0 && opcode == 0xd6 then
      let .mem false (some 0) none 0 _ := a | failure
      return .movqStore a group
    if rex == 0 && opcode == 0xc6 then
      let .reg src := a | failure
      guard ((← byte) == 1)
      return .shufpdOne group src
    if rex == 0 && opcode == 0x6f then
      match a with
      | .reg src => return .movdqaReg group src
      | .rip disp => return .movdqaRip group disp
      | .mem false (some 4) none 0 disp => return .movdqaStack group disp
      | .mem false (some 5) none 0 disp => return .movdqaFrame group disp
      | _ => failure
    let .reg src := a | failure
    let dst := extend group (rex.testBit 2)
    if opcode == 0x6e && rex.testBit 3 then return .movq dst src
    if opcode == 0x6c && !rex.testBit 3 then return .punpcklqdq dst src
    guard (rex == 0 && opcode == 0xef && src == group)
    return .clearXmm group
  if first == 0xf3 then
    let b ← byte
    let rex := if b / 16 == 4 then b else 0
    let lead ← if rex == 0 then pure b else byte
    if rex == 0x48 && lead == 0xab then return .repStosq
    if rex == 0 && lead == 0xab then return .repStosd
    if rex == 0x48 && lead == 0xa5 then return .repMovsq
    guard (lead == 0x0f)
    let op ← byte
    if op == 0x1e && rex == 0 then
      guard ((← byte) == 0xfa)
      return .endbr64
    guard (op == 0x6f)
    let (group, a) ← modRM false rex
    match a with
    | .mem .. | .rip .. => return .movdqu (extend group (rex.testBit 2)) a
    | _ => failure
  if first == 0xf0 then
    -- The signature cache sets and clears one mark with a locked byte operation.
    let b ← byte
    let rex := if b / 16 == 4 then b else 0
    let code ← if rex == 0 then pure b else byte
    guard (code == 0x08 || code == 0x20)
    let (group, a) ← modRM false rex
    let .mem .. := a | failure
    let r := extend group (rex.testBit 2)
    guard (rex != 0 || r < 4)
    return .lockByte (code == 0x20) a r
  let fs := first == 0x64
  let b ← if fs then byte else pure first
  let rex := if b / 16 == 4 then b else 0
  let code ← if rex == 0 then pure b else byte
  if fs then guard (code == 0x8b || code == 0x2b)
  if code == 0x90 && rex == 0 then return .nop
  if code == 0xc3 && rex == 0 then return .ret
  if code / 8 == 10 then return .push (extend (code % 8) (rex.testBit 0))
  if code / 8 == 11 then return .pop (extend (code % 8) (rex.testBit 0))
  if code == 0x6a && rex == 0 then return .pushImm (← signed 1)
  if code == 0xe9 then return .jmp (← signed 4).toInt
  if code == 0xeb then return .jmp (← signed 1).toInt
  if code == 0xe8 then return .call (← signed 4).toInt
  if code / 16 == 7 then return .jcc (code % 16) (← signed 1).toInt
  if code == 0x05 then return .add (rex.testBit 3) (.reg 0) (.imm (← signed 4))
  if code == 0x25 then return .band (rex.testBit 3) (.reg 0) (.imm (← signed 4))
  if code == 0x2d then return .sub (rex.testBit 3) (.reg 0) (.imm (← signed 4))
  if code == 0x3d then return .cmp (rex.testBit 3) (.reg 0) (.imm (← signed 4))
  if code == 0xa9 then return .test (rex.testBit 3) (.reg 0) (.imm (← signed 4))
  if code / 8 == 23 then
    let wide := rex.testBit 3
    let value ← little (if wide then 8 else 4)
    let dst := Operand.reg (extend (code % 8) (rex.testBit 0))
    return .mov wide dst (.imm (BitVec.ofNat 64 value))
  if code == 0x0f then escape rex else regular fs rex code

private def parse : Parser Instruction := do
  let first ← byte
  -- The output count uses the low 32 bits of R12D times an immediate.
  if first == 0x45 then
    if (← get).take 2 == [0x69, 0xe4] then
      let _ ← byte
      let _ ← byte
      return .imulR12d (BitVec.ofNat 32 (← little 4))
  -- Strict DER checks the first significant byte after a leading zero.
  if first == 0xc0 && (← get).take 2 == [0xea, 7] then
    let _ ← byte
    let _ ← byte
    return .shrDl7
  -- The checker divides the key length by eight before copying whole words.
  if first == 0xc1 then
    -- The two uint32 type switches extract bits 19 through 25.
    if (← get).take 2 == [0xea, 0x13] then
      let _ ← byte
      let _ ← byte
      return .shrEdx19
    if (← get).take 2 == [0xe9, 0x03] then
      let _ ← byte
      let _ ← byte
      return .shrEcx3
  -- The two short integer copies mask DL or REX-prefixed SIL.
  if first == 0x80 && (← get).take 2 == [0xe2, 4] then
    let _ ← byte
    let _ ← byte
    return .andByte4 false
  if first == 0x40 && (← get).take 3 == [0x80, 0xe6, 4] then
    let _ ← byte
    let _ ← byte
    let _ ← byte
    return .andByte4 true
  -- After the first byte the parser tests the two-byte bit in AL.
  if first == 0xa8 && (← get).head? == some 2 then
    let _ ← byte
    return .testRegMask 0 false 2
  -- The inline script copies in FindAndDelete test the four-byte bit in AL.
  if first == 0xa8 && (← get).head? == some 4 then
    let _ ← byte
    return .testRegMask 0 false 4
  -- FindAndDelete halves the length of its result in R14D.
  if first == 0x41 && (← get).take 2 == [0xd1, 0xee] then
    let _ ← byte
    let _ ← byte
    return .shrOne32 14
  -- The script serializer forms the length before a separator in EDX.
  if first == 0xf7 && (← get).head? == some 0xd2 then
    let _ ← byte
    return .notEdx
  -- It widens the script length in EAX before adding the block address.
  if first == 0x48 && (← get).head? == some 0x98 then
    let _ ← byte
    return .movsxd 0 (.reg 0)
  -- The uncompressed tag check compares AL with a byte immediate.
  if first == 0x3c then return .cmpByte (.reg 0) (BitVec.ofNat 8 (← byte))
  -- The checker pushes its cache pointer using RBX and a signed disp8.
  if first == 0xff && (← get).head? == some 0x73 then
    let _ ← byte
    return .pushRbx (← signed 1)
  -- The separator comparison reads one byte at RDX and tests it against R8B.
  if first == 0x44 then
    if (← get).take 2 == [0x38, 0x02] then
      let _ ← byte
      let _ ← byte
      return .cmpByteReg (.mem false (some 2) none 0 0) 8
  -- The deferred buffer return in BtcEncode calls its closure through R11.
  if first == 0x41 then
    -- The fast encoder calls PutUint32 through R8.
    if (← get).take 2 == [0xff, 0xd0] then
      let _ ← byte
      let _ ← byte
      return .callReg 8
    -- Core's VerifyWitnessProgram reaches the signature checker through R10.
    if (← get).take 2 == [0xff, 0xd2] then
      let _ ← byte
      let _ ← byte
      return .callReg 10
    if (← get).take 2 == [0xff, 0xd3] then
      let _ ← byte
      let _ ← byte
      return .callReg 11
    -- WriteVarBytes calls its closure through R12.
    if (← get).take 2 == [0xff, 0xd4] then
      let _ ← byte
      let _ ← byte
      return .callReg 12
  -- Core's signature checkers call an overriding verifier through RAX.
  if first == 0xff && (← get).head? == some 0xd0 then
    let _ ← byte
    return .callReg 0
  -- DoubleHashRaw calls the loaded closure entry in RCX.
  if first == 0xff && (← get).head? == some 0xd1 then
    let _ ← byte
    return .callRcx
  -- The virtual call reads the target from the slot addressed by RAX.
  if first == 0xff && (← get).head? == some 0x10 then
    let _ ← byte
    return .callTable
  -- The timelock checks are the third and fourth entries of the same table.
  if first == 0xff && (← get).head? == some 0x50 then
    let _ ← byte
    let d ← byte
    guard (d == 16 || d == 24)
    return .callSlot (BitVec.ofNat 64 d)
  -- The pinned caller uses PUSH r/m64 with RBP and a signed disp32.
  if first == 0xff && (← get).head? == some 0xb5 then
    let _ ← byte
    return .pushFrame (← signed 4)
  -- The witness script executor passes one local with the short displacement -120.
  if first == 0xff && (← get).take 2 == [0x75, 0x88] then
    let _ ← byte
    return .pushFrame (← signed 1)
  if first == 0x3e then
    -- The linked dispatch uses NOTRACK JMP to a register with CET off.
    guard ((← byte) == 0xff)
    let (4, .reg target) ← modRM false 0 | failure
    return .jmpReg target
  parseRemaining first

-- The writer's only extra opcode is unprefixed CALL RDX.
private def parseWriter : Parser Instruction := fun bytes =>
  if bytes.take 2 = [0xff, 0xd2] then some (.callReg 2, bytes.drop 2) else parse.run bytes

private def exactUsing (parser : Parser Instruction) (bytes : List (BitVec 8)) :
    Option Instruction := do
  guard (bytes.length ≤ 15)
  let (op, []) ← parser.run bytes | none
  return op

/-- The original decoder for the RCX caller does not accept CALL RDX. -/
def decodeRestricted (bytes : List (BitVec 8)) : Option Instruction := exactUsing parse bytes

/-- Decode one complete instruction, including the selected writer call. -/
def decodeExact (bytes : List (BitVec 8)) : Option Instruction := exactUsing parseWriter bytes

/-- Every exact slice except the two-byte CALL RDX gives the same answer
as the restricted decoder, including a rejected instruction with trailing bytes. -/
theorem decodeExact_preserved {bytes : List (BitVec 8)} (other : bytes ≠ [0xff, 0xd2]) :
    decodeExact bytes = decodeRestricted bytes := by
  by_cases lead : bytes.take 2 = [0xff, 0xd2]
  · have hh := List.take_append_drop 2 bytes
    rw [lead] at hh
    cases h : bytes.drop 2 with
    | nil =>
      rw [h] at hh
      exact False.elim (other hh.symm)
    | cons a as =>
      rw [h] at hh
      subst bytes
      simp [decodeExact, decodeRestricted, exactUsing, StateT.run, parseWriter]
      by_cases fits : as.length ≤ 12 <;> simp [guard, fits]
      all_goals rfl
  · simp only [decodeExact, decodeRestricted, exactUsing, StateT.run, parseWriter,
      ite_eq_right lead]

-- Unprefixed AH and REX-prefixed SPL use distinct register encodings.
example : decodeExact [0xf6, 0xc4, 1] = some (.testRegMask 0 true 1) ∧
    decodeExact [0x40, 0xf6, 0xc4, 1] = some (.testRegMask 4 false 1) ∧
    decodeExact [0x0f, 0xb6, 0xc4] = none ∧
    decodeExact [0x40, 0x0f, 0xb6, 0xc4] = some (.movzx 1 0 (.reg 4)) := by decide

-- Only complete encodings can select an indexed target or a 16-bit operand.
example : decodeExact [0x41, 0xff, 0x24, 0xd0] =
      some (.jmpMem (.mem false (some 8) (some 2) 3 0)) ∧
    decodeExact [0x41, 0xff, 0x24] = none ∧ decodeExact [0x66, 0xff, 0x20] = none ∧
    decodeExact [0x66, 0x85, 0xc0] = some (.testWord 0 0) ∧
    decodeExact [0x66, 0x89, 0x44, 0x24, 0x28] =
      some (.storeWord (.mem false (some 4) none 0 40) 0) ∧
    decodeExact [0x66, 0x83, 0x38, 0xff] =
      some (.cmpWord (.mem false (some 0) none 0 0) 0xffff) ∧
    decodeExact [0x66, 0x83, 0x38] = none := by decide +kernel

-- The two bytes of the immediate follow the displacement in memory order.
example : decodeExact [0x66, 0xc7, 0x40, 0x01, 0xa9, 0x14] =
      some (.storeImmWord (.mem false (some 0) none 0 1) 0x14a9) ∧
    decodeExact [0x66, 0xc7, 0x44, 0x03, 0xfe, 0x88, 0xac] =
      some (.storeImmWord (.mem false (some 3) (some 0) 0 (-2)) 0xac88) ∧
    decodeExact [0x66, 0xc7, 0xc0, 0xa9, 0x14] = none ∧
    decodeExact [0x66, 0xc7, 0x48, 0x01, 0xa9, 0x14] = none ∧
    decodeExact [0x66, 0xc7, 0x40, 0x01, 0xa9] = none := by decide +kernel

-- A locked byte operation needs a memory destination and a low byte register.
example : decodeExact [0xf0, 0x08, 0x14, 0x06] =
      some (.lockByte false (.mem false (some 6) (some 0) 0 0) 2) ∧
    decodeExact [0xf0, 0x44, 0x08, 0x1c, 0x02] =
      some (.lockByte false (.mem false (some 2) (some 0) 0 0) 11) ∧
    decodeExact [0xf0, 0x42, 0x20, 0x04, 0x06] =
      some (.lockByte true (.mem false (some 6) (some 8) 0 0) 0) ∧
    decodeExact [0xf0, 0x08, 0xd0] = none ∧ decodeExact [0xf0, 0x08, 0x24, 0x06] = none ∧
    decodeExact [0xf0, 0x09, 0x14, 0x06] = none := by decide +kernel

-- The byte forms of the signature cache and their 32-bit shifts by CL.
example : decodeExact [0xd2, 0xc2] = some (.rolCl 2) ∧ decodeExact [0xd2, 0xc4] = none ∧
    decodeExact [0x41, 0xd3, 0xe3] = some (.shl32Cl 11) ∧
    decodeExact [0x49, 0xd3, 0xe1] = some (.shlCl 9) ∧
    decodeExact [0xd3, 0xe8] = none ∧ decodeExact [0x49, 0xd3, 0xe8] = none ∧
    decodeExact [0x80, 0x44, 0x24, 0x0f, 1] =
      some (.addImmByte (.mem false (some 4) none 0 15) 1) ∧
    decodeExact [0x80, 0xc1, 1] = none ∧
    decodeExact [0x48, 0x09, 0x04, 0xea] =
      some (.borStore true (.mem false (some 2) (some 5) 3 0) 0) ∧
    decodeExact [0x0f, 0xa3, 0xcd] = some (.btReg32 5 1) ∧
    decodeExact [0x41, 0x0f, 0xa3, 0xcd] = none := by decide +kernel

-- BT wraps its index to the operand width. The accumulator immediate is signed.
example : decodeExact [0x0f, 0xba, 0xe2, 37] = some (.bt 2 5) ∧
    decodeExact [0x48, 0x0f, 0xba, 0xe2, 37] = some (.bt 2 37) ∧
    decodeExact [0x48, 0x05, 0xff, 0xff, 0xff, 0xff] =
      some (.add true (.reg 0) (.imm (-1))) ∧
    decodeExact [0x48, 0x0f, 0x4c, 0xf2] = some (.cmov 12 6 (.reg 2)) ∧
    decodeExact [0x0f, 0x10, 0x01] = some (.movdqu 0 (.mem false (some 1) none 0 0)) ∧
    decodeExact [0x0f, 0x10, 0xc1] = none := by decide +kernel

-- The accumulator AND sign-extends its immediate and rejects a short one.
example : decodeExact [0x25, 0x80, 0, 0, 0] = some (.band false (.reg 0) (.imm 0x80)) ∧
    decodeExact [0x48, 0x25, 0, 0, 0, 0x80] =
      some (.band true (.reg 0) (.imm 0xffffffff80000000)) ∧
    decodeExact [0x25, 0x80, 0, 0] = none := by decide +kernel

-- OR takes a sign-extended byte for a register and has no memory form. The
-- signed greater condition is supported for a 64-bit CMOV.
example : decodeExact [0x83, 0xca, 1] = some (.borImm false 2 1) ∧
    decodeExact [0x83, 0xce, 1] = some (.borImm false 6 1) ∧
    decodeExact [0x83, 0xca] = none ∧ decodeExact [0x83, 0x08, 1] = none ∧
    decodeExact [0x48, 0x0f, 0x4f, 0xda] = some (.cmov 15 3 (.reg 2)) ∧
    decodeExact [0x0f, 0x4f, 0xda] = none := by decide +kernel

-- Only register operands are supported, with REX.R and REX.B applied independently.
example : decodeExact [0x66, 0x48, 0x0f, 0x6e, 0xc1] = some (.movq 0 1) ∧
    decodeExact [0x66, 0x4c, 0x0f, 0x6e, 0xf8] = some (.movq 15 0) ∧
    decodeExact [0x66, 0x49, 0x0f, 0x6e, 0xc7] = some (.movq 0 15) ∧
    decodeExact [0x66, 0x0f, 0x6c, 0xc0] = some (.punpcklqdq 0 0) ∧
    decodeExact [0x66, 0x45, 0x0f, 0x6c, 0xfe] = some (.punpcklqdq 15 14) := by decide +kernel

-- Unsupported operand widths, memory forms, padding prefixes and truncation all fail.
example : decodeExact [0x66, 0x0f, 0x6e, 0xc1] = none ∧
    decodeExact [0x66, 0x48, 0x0f, 0x6e, 0x01] = none ∧
    decodeExact [0x66, 0x0f, 0x6c, 0x00] = none ∧
    decodeExact [0x66, 0x2e, 0x0f, 0x6c, 0xc0] = none ∧
    decodeExact [0x66, 0x48, 0x0f, 0x6e] = none ∧
    decodeExact [0x66, 0x0f, 0x6c] = none := by decide +kernel

-- A linked import jumps through a slot relative to the end of the instruction.
example : decodeExact [0xff, 0x25, 0xa2, 0x4d, 0xf6, 0] =
      some (.jmpMem (.rip 0xf64da2)) ∧
    decodeExact [0xff, 0x25, 0, 0, 0, 0x80] =
      some (.jmpMem (.rip 0xffffffff80000000)) ∧
    decodeExact [0xff, 0x25, 0xa2, 0x4d, 0xf6] = none ∧
    decodeExact [0xff, 0x15, 0, 0, 0, 0] = none := by decide +kernel

-- Neither a truncated displacement nor an unsupported jump can retire.
example : decodeExact [0x3e, 0xff, 0xe0] = some (.jmpReg 0) ∧
    decodeExact [0x3e, 0xff] = none ∧ decodeExact [0x3e, 0xff, 0x20] = none ∧
    decodeExact [0xf3, 0x0f, 0x6f, 0x5d] = none ∧
    decodeExact [0xf3, 0x0f, 0x6f, 0x5d, 0] =
      some (.movdqu 3 (.mem false (some 5) none 0 0)) := by decide

/-- Fetch incrementally. Once a complete decode succeeds, larger budgets
return that same result without fetching another byte. -/
def firstDecode (bytes : Nat → List (BitVec 8)) : Nat → Option (Instruction × Nat)
  | 0 => none
  | n + 1 =>
    match firstDecode bytes n with
    | some result => some result
    | none => (decodeExact (bytes (n + 1))).map (·, n + 1)

/-- Increasing the fetch budget never changes an already complete decode. -/
theorem firstDecode_stable {bytes : Nat → List (BitVec 8)} {n k : Nat}
    {r : Instruction × Nat} (h : firstDecode bytes n = some r) (le : n ≤ k) :
    firstDecode bytes k = some r := by
  induction le with
  | refl => exact h
  | step _ ih => rw [firstDecode, ih]

/-- The result of incremental fetch depends only on slices up to its budget. -/
theorem firstDecode_congr {a b : Nat → List (BitVec 8)} {n : Nat}
    (h : ∀ i, i ≤ n → a i = b i) : firstDecode a n = firstDecode b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [firstDecode, firstDecode, ih (fun i hi => h i (by omega)), h _ (Nat.le_refl _)]

/-- Decode the remaining bytes at an offset in a symbol of the specified size.
The incremental fetch must reproduce the exact consumed slice. -/
def decodeFrom (bytes : List (BitVec 8)) (off size : Nat) : Option (Instruction × Nat) :=
  let window := bytes.take 15
  match parseWriter.run window with
  | none => none
  | some (op, rest) =>
    let n := window.length - rest.length
    if 0 < n ∧ n ≤ 15 ∧ off + n ≤ size ∧
        firstDecode (fun k => bytes.take k) n = some (op, n) then
      some (op, n)
    else none

/-- Decode at a symbol offset and report the actual number of consumed bytes.
Recheck precisely that slice in isolation, so a step needs no lookahead. -/
def decodeAt (code : Array (BitVec 8)) (off : Nat) : Option (Instruction × Nat) :=
  decodeFrom (code.toList.drop off) off code.size

/-- A successful decode fits in the symbol and needs exactly the reported
slice. No adjacent byte participates in the isolated decode. -/
theorem decodeAt_first {code : Array (BitVec 8)} {off n : Nat} {op : Instruction}
    (h : decodeAt code off = some (op, n)) :
    0 < n ∧ n ≤ 15 ∧ off + n ≤ code.size ∧
      firstDecode (fun k => (code.toList.drop off).take k) n = some (op, n) := by
  unfold decodeAt decodeFrom at h
  dsimp only at h
  split at h
  · contradiction
  · split at h
    · cases Option.some.inj h
      assumption
    · contradiction

end BtcLean.Impl.ISA.X86
