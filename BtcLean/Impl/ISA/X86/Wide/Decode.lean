import BtcLean.Impl.ISA.X86.Wide.Instruction
import BtcLean.Impl.ISA.X86.Wide.Parser

/-!
  # Decoding the x86-64 instructions of block validation

  An instruction has up to four prefixes, an optional REX byte, one or two
  opcode bytes, an operand byte with its displacement and an immediate. The
  decoder follows the opcode map of the manual. It refuses what it does not
  know: address-size prefixes, segments other than FS, and a LOCK prefix
  without a memory destination. The prefixes 2E and 3E have no effect in long
  mode.

  The module `DecodeLocal` proves that the instruction depends only on the
  bytes that it consumes.
-/

namespace BtcLean.Impl.ISA.X86.Wide

/-- A register number with its extension bit. -/
def extendReg (rex bit r : Nat) : Nat := if rex.testBit bit then r + 8 else r

/-- Without a REX byte the byte registers 4 to 7 are AH, CH, DH and BH. -/
def byteReg (n rex r : Nat) : Nat := if n = 8 ∧ rex = 0 ∧ 4 ≤ r then r + 12 else r

/-- The operand of `n` bits that the fields `mode` and `rm` select. -/
def address (fs : Bool) (rex n mode rm : Nat) : Parser Operand := do
  if mode = 3 then
    check (!fs)
    return .reg (byteReg n rex (extendReg rex 0 rm))
  if rm = 4 then
    let sib ← byte
    let i := extendReg rex 1 (sib / 8 % 8)
    let index := if i = 4 then none else some i
    if mode = 0 ∧ sib % 8 = 5 then return .mem fs none index (sib / 64) (← signed 4)
    let base := some (extendReg rex 0 (sib % 8))
    let disp ← if mode = 0 then pure 0 else signed (if mode = 1 then 1 else 4)
    return .mem fs base index (sib / 64) disp
  if mode = 0 ∧ rm = 5 then
    check (!fs)
    return .rip (← signed 4)
  let disp ← if mode = 0 then pure 0 else signed (if mode = 1 then 1 else 4)
  return .mem fs (some (extendReg rex 0 rm)) none 0 disp

/-- The operand byte: the middle field and the operand of `n` bits. -/
def modRM (fs : Bool) (rex n : Nat) : Parser (Nat × Operand) := do
  let m ← byte
  return (m / 8 % 8, ← address fs rex n (m / 64) (m % 8))

/-- The same with the middle field read as a register of `n` bits. -/
def pair (fs : Bool) (rex n : Nat) : Parser (Nat × Operand) := do
  let (r, a) ← modRM fs rex n
  return (byteReg n rex (extendReg rex 2 r), a)

/-- An operand in memory. -/
def inMemory : Operand → Bool
  | .mem .. | .rip .. => true
  | _ => false

/-- An immediate operand for an operation on `n` bits. -/
def immediate (n : Nat) : Parser Operand := do
  return .imm (← signed (if n = 8 then 1 else if n = 16 then 2 else 4))

/-- A shift count. Shifts of 8 and 16 bits need a literal below the size. -/
def turned (op : Turn) (n : Nat) (dst : Operand) (count : Option Nat) : Parser Instruction := do
  match count with
  | some k => check (decide (k < n) || decide (32 ≤ n))
  | none => check (decide (32 ≤ n))
  check ((op != .rcl && op != .rcr) || count == some 1)
  return .turn op n dst count

/-- The one-byte opcodes below 80. `n` is the operand size of the odd opcodes. -/
def lower (fs : Bool) (rex n code : Nat) : Parser Instruction := do
  let wide := if code % 2 = 0 then 8 else n
  if code < 0x40 then
    let op := Alu.of (code / 8)
    match code % 8 with
    | 0 | 1 =>
      let (r, a) ← pair fs rex wide
      return .alu op wide a (.reg r)
    | 2 | 3 =>
      let (r, a) ← pair fs rex wide
      return .alu op wide (.reg r) a
    | 4 | 5 =>
      check (!fs)
      return .alu op wide (.reg 0) (← immediate wide)
    | _ => failure
  if code / 16 = 5 then
    check (!fs && n != 16)
    let r := extendReg rex 0 (code % 8)
    return if code < 0x58 then .push (.reg r) else .pop r
  if code / 16 = 7 then
    check (!fs && n != 16)
    return .jcc (code % 16) (← signed 1)
  match code with
  | 0x63 =>
    check (n == 64)
    let (r, a) ← pair fs rex 64
    return .extend true 32 64 r a
  | 0x68 | 0x6a =>
    check (!fs && n != 16)
    return .push (.imm (← signed (if code = 0x68 then 4 else 1)))
  | 0x69 | 0x6b =>
    let (r, a) ← pair fs rex n
    return .imul n r a (← if code = 0x69 then immediate n else immediate 8)
  | _ => failure

/-- The one-byte opcodes from 80. `rep` is the repeat prefix or zero. -/
def upper (fs : Bool) (rep rex n code : Nat) : Parser Instruction := do
  let wide := if code % 2 = 0 then 8 else n
  if code / 16 = 11 then
    check (!fs)
    let r := extendReg rex 0 (code % 8)
    if code < 0xb8 then return .mov 8 (.reg (byteReg 8 rex r)) (← immediate 8)
    let value ← little (n / 8)
    return .mov n (.reg r) (.imm (BitVec.ofNat 64 value))
  match code with
  | 0x80 | 0x81 | 0x83 =>
    let (op, a) ← modRM fs rex wide
    return .alu (.of op) wide a (← if code = 0x83 then immediate 8 else immediate wide)
  | 0x84 | 0x85 =>
    let (r, a) ← pair fs rex wide
    return .test wide a (.reg r)
  | 0x86 | 0x87 =>
    let (r, a) ← pair fs rex wide
    return .xchg wide a r
  | 0x88 | 0x89 =>
    let (r, a) ← pair fs rex wide
    return .mov wide a (.reg r)
  | 0x8a | 0x8b =>
    let (r, a) ← pair fs rex wide
    return .mov wide (.reg r) a
  | 0x8d =>
    check (n != 16)
    let (r, a) ← pair false rex n
    check (inMemory a)
    return .lea n r a
  | 0x90 =>
    check (rex == 0)
    return .nop
  | 0x98 => return .extend true (n / 2) n 0 (.reg 0)
  | 0x99 => return .signs n
  | 0xa5 =>
    check (rep == 0xf3 && n == 64)
    return .repMovsq
  | 0xa8 | 0xa9 =>
    check (!fs)
    return .test wide (.reg 0) (← immediate wide)
  | 0xab =>
    check (rep == 0xf3 && n != 16)
    return if n = 64 then .repStosq else .repStosd
  | 0xc0 | 0xc1 =>
    let (op, a) ← modRM fs rex wide
    let some op := Turn.of op | failure
    turned op wide a (some ((← byte) % (if n = 64 then 64 else 32)))
  | 0xd0 | 0xd1 =>
    let (op, a) ← modRM fs rex wide
    let some op := Turn.of op | failure
    turned op wide a (some 1)
  | 0xd2 | 0xd3 =>
    let (op, a) ← modRM fs rex wide
    let some op := Turn.of op | failure
    turned op wide a none
  | 0xc3 =>
    check (rex == 0 && n != 16)
    return .ret
  | 0xc6 | 0xc7 =>
    let (op, a) ← modRM fs rex wide
    check (op == 0)
    return .mov wide a (← immediate wide)
  | 0xc9 =>
    check (n != 16)
    return .leave
  | 0xe8 =>
    check (!fs && n != 16)
    return .call (← signed 4)
  | 0xe9 | 0xeb =>
    check (!fs && n != 16)
    return .jmp (← signed (if code = 0xe9 then 4 else 1))
  | 0xf6 | 0xf7 =>
    let (op, a) ← modRM fs rex wide
    match op with
    | 0 => return .test wide a (← immediate wide)
    | 2 => return .not wide a
    | 3 => return .neg wide a
    | 4 | 5 =>
      check (decide (32 ≤ wide))
      return .mul (op == 5) wide a
    | 6 | 7 =>
      check (decide (32 ≤ wide))
      return .div (op == 7) wide a
    | _ => failure
  | 0xfe | 0xff =>
    let (op, a) ← modRM fs rex wide
    if op = 0 then return .inc wide a
    if op = 1 then return .dec wide a
    -- The remaining forms have operands of 64 bits.
    check (code == 0xff && n != 16)
    match op with
    | 2 => return .invoke a
    | 4 => return .jump a
    | 6 => return .push a
    | _ => failure
  | _ => failure

/-- The one-byte opcodes. -/
def primary (fs : Bool) (rep rex n code : Nat) : Parser Instruction :=
  if code < 0x80 then lower fs rex n code else upper fs rep rex n code

/-- The slot of the low half of a vector register. -/
def low (r : Nat) : Nat := 16 + 2 * r

/-- The vector opcodes. `rep` is the repeat prefix or zero, and `size` tells
that the operand-size prefix is present. -/
def vector (fs size : Bool) (rep rex code : Nat) : Parser Instruction := do
  let n := if rex.testBit 3 then 64 else 32
  let general := (code == 0x2a || code == 0x6e || code == 0x7e && rep == 0)
  let (group, a) ← modRM fs rex 64
  let r := extendReg rex 2 group
  -- The bit operations and the moves of full registers have several encodings.
  let plain := rep == 0
  let packed := size && rep == 0
  check (!(size && rep != 0))
  check (general || code == 0x2c || !rex.testBit 3)
  match code with
  | 0x10 =>
    if plain then return .move false (.reg r) a
    match a with
    | .reg s =>
      check (rep == 0xf2)
      return .merge r s
    | _ => return .load (if rep = 0xf2 then 64 else 32) r a
  | 0x11 =>
    if plain then return .move false a (.reg r)
    match a with
    | .reg s =>
      check (rep == 0xf2)
      return .merge s r
    | _ => return .store (if rep = 0xf2 then 64 else 32) a r
  | 0x12 =>
    check (plain && (!size || inMemory a))
    return .half false r a
  | 0x13 | 0x17 =>
    check (plain && inMemory a)
    return .storeHalf (code == 0x17) a r
  | 0x14 =>
    check plain
    return .lanes (if size then .lowQ else .lowD) r a
  | 0x15 =>
    check plain
    return .lanes (if size then .highQ else .highD) r a
  | 0x16 =>
    check (plain && (!size || inMemory a))
    return .half true r a
  | 0x28 =>
    check plain
    return .move true (.reg r) a
  | 0x29 =>
    check plain
    return .move true a (.reg r)
  | 0x2a =>
    check (rep == 0xf2)
    return .toReal n r a
  | 0x2c =>
    check (rep == 0xf2)
    return .ofReal n r a
  | 0x2e | 0x2f =>
    check packed
    return .compareReal r a
  | 0x54 | 0xdb =>
    check (plain && (size || code == 0x54))
    return .lanes .and r a
  | 0x55 | 0xdf =>
    check (plain && (size || code == 0x55))
    return .lanes .andNot r a
  | 0x56 | 0xeb =>
    check (plain && (size || code == 0x56))
    return .lanes .or r a
  | 0x57 | 0xef =>
    check (plain && (size || code == 0x57))
    return .lanes .xor r a
  | 0x58 | 0x59 | 0x5c | 0x5e =>
    check (rep == 0xf2)
    return .real (if code = 0x58 then .add else if code = 0x59 then .mul
      else if code = 0x5c then .sub else .div) r a
  | 0x62 | 0x6a | 0x6c | 0x6d | 0x76 | 0xd4 | 0xfa | 0xfb | 0xfe =>
    check packed
    return .lanes (match code with
      | 0x62 => .lowD
      | 0x6a => .highD
      | 0x6c => .lowQ
      | 0x6d => .highQ
      | 0x76 => .equalD
      | 0xd4 => .addQ
      | 0xfa => .subD
      | 0xfb => .subQ
      | _ => .addD) r a
  | 0x6e =>
    check packed
    return .load n r a
  | 0x6f =>
    check (packed || rep == 0xf3)
    return .move packed (.reg r) a
  | 0x70 =>
    check packed
    return .shuffle r a (← byte)
  | 0x72 =>
    let .reg s := a | failure
    check (packed && (group == 2 || group == 6))
    return .shiftLanes (group == 6) 32 s (← byte)
  | 0x73 =>
    let .reg s := a | failure
    check packed
    match group with
    | 2 | 6 => return .shiftLanes (group == 6) 64 s (← byte)
    | 3 | 7 => return .shiftBytes (group == 7) s (← byte)
    | _ => failure
  | 0x7e =>
    -- With F3 the source is a vector register or memory.
    if rep = 0xf3 then
      return .load 64 r (match a with | .reg s => .reg (low s) | _ => a)
    check packed
    return .store n a r
  | 0x7f =>
    check (packed || rep == 0xf3)
    return .move packed a (.reg r)
  | 0xc6 =>
    check packed
    return .shufpd r a (← byte)
  | 0xd6 =>
    check packed
    match a with
    | .reg s => return .load 64 s (.reg (low r))
    | _ => return .store 64 a r
  | _ => failure

/-- The two-byte opcodes on general registers. -/
def escaped (fs : Bool) (rep rex n code : Nat) : Parser Instruction := do
  let wide := if code % 2 = 0 then 8 else n
  if code / 16 = 4 then
    let (r, a) ← pair fs rex n
    return .cmov (code % 16) n r a
  if code / 16 = 8 then
    check (!fs && n != 16)
    return .jcc (code % 16) (← signed 4)
  if code / 16 = 9 then
    let (_, a) ← modRM fs rex 8
    return .setcc (code % 16) a
  if code / 8 = 25 then
    check (!fs && decide (32 ≤ n))
    return .bswap n (extendReg rex 0 (code % 8))
  match code with
  | 0x1e =>
    check (rep == 0xf3 && (← byte) == 0xfa)
    return .nop
  | 0x1f =>
    let (group, _) ← modRM fs rex n
    check (group == 0)
    return .nop
  | 0xa3 | 0xab | 0xb3 | 0xbb =>
    let (r, a) ← pair fs rex n
    -- With a register as its index the operand in memory has no fixed size.
    check (!inMemory a)
    return match code with
      | 0xa3 => .bt n a (.reg r)
      | 0xab => .bts n a (.reg r)
      | 0xb3 => .btr n a (.reg r)
      | _ => .btc n a (.reg r)
  | 0xba =>
    let (op, a) ← modRM fs rex n
    let i ← immediate 8
    match op with
    | 4 => return .bt n a i
    | 5 => return .bts n a i
    | 6 => return .btr n a i
    | 7 => return .btc n a i
    | _ => failure
  | 0xa4 | 0xac =>
    check (decide (32 ≤ n))
    let (r, a) ← pair fs rex n
    return .double (code == 0xa4) n a r (some ((← byte) % (if n = 64 then 64 else 32)))
  | 0xa5 | 0xad =>
    check (decide (32 ≤ n))
    let (r, a) ← pair fs rex n
    return .double (code == 0xa5) n a r none
  | 0xaf =>
    let (r, a) ← pair fs rex n
    return .imul n r (.reg r) a
  | 0xb0 | 0xb1 =>
    let (r, a) ← pair fs rex wide
    return .cmpxchg wide a r
  | 0xc0 | 0xc1 =>
    let (r, a) ← pair fs rex wide
    return .xadd wide a r
  | 0xb6 | 0xbe =>
    let (r, a) ← modRM fs rex 8
    return .extend (code == 0xbe) 8 n (extendReg rex 2 r) a
  | 0xb7 | 0xbf =>
    let (r, a) ← pair fs rex n
    return .extend (code == 0xbf) 16 n r a
  | 0xbc =>
    let (r, a) ← pair fs rex n
    return if rep = 0xf3 then .tzcnt n r a else .bsf n r a
  | 0xbd =>
    check (rep == 0)
    let (r, a) ← pair fs rex n
    return .bsr n r a
  | _ => failure

/-- The instructions that take a LOCK prefix, with a destination in memory. -/
def lockable : Instruction → Bool
  | .alu op _ dst _ => op != .cmp && inMemory dst
  | .not _ dst | .neg _ dst | .inc _ dst | .dec _ dst | .bts _ dst _ | .btr _ dst _
  | .btc _ dst _ | .xchg _ dst _ | .xadd _ dst _ | .cmpxchg _ dst _ => inMemory dst
  | _ => false

/-- Is this an opcode of the vector unit? -/
def isVector (code : Nat) : Bool :=
  decide (0x10 ≤ code ∧ code < 0x18 ∨ 0x28 ≤ code ∧ code < 0x30 ∨ 0x50 ≤ code ∧ code < 0x80 ∨
    code = 0xc6 ∨ 0xd0 ≤ code)

/-- The instruction behind its prefixes. -/
def body (size lock fs : Bool) (rep first : Nat) : Parser Instruction := do
  let rex := if first / 16 = 4 then first else 0
  let code ← if rex = 0 then pure first else byte
  let n := if rex.testBit 3 then 64 else if size then 16 else 32
  if code = 0x0f then
    let second ← byte
    if isVector second then
      check !lock
      vector fs size rep rex second
    else
      check (rep == 0 || second == 0x1e || second == 0xbc)
      let op ← escaped fs rep rex n second
      check (!lock || lockable op)
      return op
  else
    check (rep == 0 || code == 0xa5 || code == 0xab || code == 0x90 || code == 0xc3)
    let op ← primary fs rep rex n code
    check (!lock || lockable op)
    return op

/-- One instruction with at most `k` prefixes. -/
def prefixed (size lock fs : Bool) (rep : Nat) : Nat → Parser Instruction
  | 0 => failure
  | k + 1 => do
    let first ← byte
    match first with
    | 0x66 => prefixed true lock fs rep k
    | 0xf0 => prefixed size true fs rep k
    | 0x64 => prefixed size lock true rep k
    | 0xf2 | 0xf3 => prefixed size lock fs first k
    | 0x2e | 0x3e => prefixed size lock fs rep k
    | _ => body size lock fs rep first

/-- One instruction. -/
def decode : Parser Instruction := prefixed false false false 0 8

end BtcLean.Impl.ISA.X86.Wide
