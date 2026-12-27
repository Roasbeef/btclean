import Lean.Elab.Deriving.ToExpr

/-!
  # RV64 integer instructions used by the pinned btcd and Core functions

  The decoder reads the architectural bit fields directly from little-endian
  instruction parcels. Compressed forms expand into the corresponding integer
  operation with a two-byte fallthrough. Unsupported encodings return none.
-/

namespace BtcLean.Impl.Btcd.RiscV

/-- A register or virtual address on RV64. -/
abbrev Word := BitVec 64

/-- Operations in the sequential RV64 fragment emitted for the proved functions. -/
inductive Instruction where
  | addi (rd rs : Nat) (imm : Word)
  | addiw (rd rs : Nat) (imm : Word)
  | addw (rd rs rt : Nat)
  | subw (rd rs rt : Nat)
  | auipc (rd : Nat) (imm : Word)
  | sub (rd rs rt : Nat)
  | mul (rd rs rt : Nat)
  | mulhu (rd rs rt : Nat)
  | lb (rd rs : Nat) (imm : Word)
  | lui (rd : Nat) (imm : Word)
  | add (rd rs rt : Nat)
  | andi (rd rs : Nat) (imm : Word)
  | xori (rd rs : Nat) (imm : Word)
  | ori (rd rs : Nat) (imm : Word)
  | sltiu (rd rs : Nat) (imm : Word)
  | slt (rd rs rt : Nat)
  | sltu (rd rs rt : Nat)
  | fence
  | band (rd rs rt : Nat)
  | bor (rd rs rt : Nat)
  | bxor (rd rs rt : Nat)
  | slli (rd rs count : Nat)
  | srli (rd rs count : Nat)
  | srai (rd rs count : Nat)
  | slliw (rd rs count : Nat)
  | srliw (rd rs count : Nat)
  | sraiw (rd rs count : Nat)
  | sll (rd rs rt : Nat)
  | srl (rd rs rt : Nat)
  | sra (rd rs rt : Nat)
  | load (rd rs width : Nat) (imm : Word)
  | lw (rd rs : Nat) (imm : Word)
  | sb (rs rt : Nat) (imm : Word)
  | sh (rs rt : Nat) (imm : Word)
  | sw (rs rt : Nat) (imm : Word)
  | sd (rs rt : Nat) (imm : Word)
  | beq (rs rt : Nat) (disp : Word)
  | bne (rs rt : Nat) (disp : Word)
  | bltu (rs rt : Nat) (disp : Word)
  | blt (rs rt : Nat) (disp : Word)
  | bge (rs rt : Nat) (disp : Word)
  | bgeu (rs rt : Nat) (disp : Word)
  | jal (rd : Nat) (disp : Word)
  | jalr (rd rs : Nat) (imm : Word)
  | lrDaq (rd rs : Nat)
  | mulw (rd rs rt : Nat)
  | sllw (rd rs rt : Nat)
  | sraw (rd rs rt : Nat)
  deriving DecidableEq, Repr, Lean.ToExpr

private def bits (w lo n : Nat) : Nat := (w / 2^lo) % 2^n

private def sx (n v : Nat) : Word := (BitVec.ofNat n v).signExtend 64

/-- Decode the supported standard 32-bit encodings, including the discontiguous
signed branch and jump displacements. -/
def decode32 (w : Nat) : Option Instruction := Id.run do
  let rd := bits w 7 5
  let a := bits w 15 5
  let b := bits w 20 5
  let f := bits w 12 3
  let imm := sx 12 (bits w 20 12)
  let branch := sx 13 (bits w 31 1 * 4096 + bits w 7 1 * 2048 +
    bits w 25 6 * 32 + bits w 8 4 * 2)
  match bits w 0 7 with
  -- The only atomic encoding is LR.D with acquire ordering and no release bit.
  -- The high bits include the zero second source and exclude overwide words.
  | 0x2f => return if w / 2^20 = 0x140 ∧ f = 3 then some (.lrDaq rd a) else none
  | 0x0f => return if w = 0x0ff0000f then some .fence else none
  | 0x17 => return some (.auipc rd (sx 32 (bits w 12 20 * 4096)))
  | 0x37 => return some (.lui rd (sx 32 (bits w 12 20 * 4096)))
  | 0x1b =>
    match f, bits w 25 7 with
    | 0, _ => return some (.addiw rd a imm)
    | 1, 0 => return some (.slliw rd a b)
    | 5, 0 => return some (.srliw rd a b)
    | 5, 32 => return some (.sraiw rd a b)
    | _, _ => return none
  | 0x13 =>
    match f, bits w 26 6 with
    | 0, _ => return some (.addi rd a imm)
    | 3, _ => return some (.sltiu rd a imm)
    | 4, _ => return some (.xori rd a imm)
    | 6, _ => return some (.ori rd a imm)
    | 7, _ => return some (.andi rd a imm)
    | 1, 0 => return some (.slli rd a (bits w 20 6))
    | 5, 0 => return some (.srli rd a (bits w 20 6))
    | 5, 16 => return some (.srai rd a (bits w 20 6))
    | _, _ => return none
  | 0x3b =>
    match f, bits w 25 7 with
    | 0, 0 => return some (.addw rd a b)
    | 0, 32 => return some (.subw rd a b)
    | 0, 1 => return some (.mulw rd a b)
    | 1, 0 => return some (.sllw rd a b)
    | 5, 32 => return some (.sraw rd a b)
    | _, _ => return none
  | 0x33 =>
    match f, bits w 25 7 with
    | 0, 0 => return some (.add rd a b)
    | 0, 32 => return some (.sub rd a b)
    | 0, 1 => return some (.mul rd a b)
    | 3, 1 => return some (.mulhu rd a b)
    | 1, 0 => return some (.sll rd a b)
    | 2, 0 => return some (.slt rd a b)
    | 3, 0 => return some (.sltu rd a b)
    | 4, 0 => return some (.bxor rd a b)
    | 5, 0 => return some (.srl rd a b)
    | 5, 32 => return some (.sra rd a b)
    | 6, 0 => return some (.bor rd a b)
    | 7, 0 => return some (.band rd a b)
    | _, _ => return none
  | 0x03 =>
    match f with
    | 0 => return some (.lb rd a imm)
    | 4 => return some (.load rd a 1 imm)
    | 5 => return some (.load rd a 2 imm)
    | 2 => return some (.lw rd a imm)
    | 3 => return some (.load rd a 8 imm)
    | 6 => return some (.load rd a 4 imm)
    | _ => return none
  | 0x23 =>
    let offset := sx 12 (bits w 25 7 * 32 + bits w 7 5)
    match f with
    | 0 => return some (.sb a b offset)
    | 1 => return some (.sh a b offset)
    | 2 => return some (.sw a b offset)
    | 3 => return some (.sd a b offset)
    | _ => return none
  | 0x63 =>
    match f with
    | 0 => return some (.beq a b branch)
    | 1 => return some (.bne a b branch)
    | 6 => return some (.bltu a b branch)
    | 4 => return some (.blt a b branch)
    | 5 => return some (.bge a b branch)
    | 7 => return some (.bgeu a b branch)
    | _ => return none
  | 0x6f => return some (.jal rd (sx 21 (bits w 31 1 * 1048576 + bits w 12 8 * 4096 +
      bits w 20 1 * 2048 + bits w 21 10 * 2)))
  | 0x67 => return if f = 0 then some (.jalr rd a imm) else none
  | _ => return none

/-- Decode the compressed forms used by the linked functions. -/
def decode16 (w : Nat) : Option Instruction := Id.run do
  let rd := bits w 7 5
  let rs := bits w 2 5
  let ci := bits w 12 1 * 32 + rs
  match bits w 0 2, bits w 13 3 with
  | 0, 0 =>
    let offset := bits w 7 4 * 64 + bits w 11 2 * 16 + bits w 5 1 * 8 + bits w 6 1 * 4
    return if offset = 0 then none else some (.addi (8 + bits w 2 3) 2 (BitVec.ofNat 64 offset))
  | 0, 2 =>
    let offset := bits w 5 1 * 64 + bits w 10 3 * 8 + bits w 6 1 * 4
    return some (.lw (8 + bits w 2 3) (8 + bits w 7 3) (BitVec.ofNat 64 offset))
  | 0, 3 =>
    let offset := bits w 5 2 * 64 + bits w 10 3 * 8
    return some (.load (8 + bits w 2 3) (8 + bits w 7 3) 8 (BitVec.ofNat 64 offset))
  | 0, 6 =>
    let offset := bits w 5 1 * 64 + bits w 10 3 * 8 + bits w 6 1 * 4
    return some (.sw (8 + bits w 7 3) (8 + bits w 2 3) (BitVec.ofNat 64 offset))
  | 0, 7 =>
    let offset := bits w 5 2 * 64 + bits w 10 3 * 8
    return some (.sd (8 + bits w 7 3) (8 + bits w 2 3) (BitVec.ofNat 64 offset))
  | 1, 0 => return some (.addi rd rd (sx 6 ci))
  | 1, 1 => return if rd = 0 then none else some (.addiw rd rd (sx 6 ci))
  | 1, 2 => return some (.addi rd 0 (sx 6 ci))
  | 1, 3 =>
    if rd = 0 ∨ ci = 0 then return none
    if rd = 2 then
      let offset := bits w 12 1 * 512 + bits w 3 2 * 128 + bits w 5 1 * 64 +
        bits w 2 1 * 32 + bits w 6 1 * 16
      return some (.addi 2 2 (sx 10 offset))
    return some (.lui rd (sx 18 (ci * 4096)))
  | 1, 4 =>
    let dst := 8 + bits w 7 3
    if bits w 10 2 = 0 then return some (.srli dst dst ci)
    if bits w 10 2 = 1 then return some (.srai dst dst ci)
    if bits w 10 2 = 2 then return some (.andi dst dst (sx 6 ci))
    if bits w 10 3 = 7 then
      let src := 8 + bits w 2 3
      if bits w 5 2 = 0 then return some (.subw dst dst src)
      if bits w 5 2 = 1 then return some (.addw dst dst src)
      return none
    if bits w 10 3 = 3 then
      let src := 8 + bits w 2 3
      if bits w 5 2 = 0 then return some (.sub dst dst src)
      if bits w 5 2 = 1 then return some (.bxor dst dst src)
      if bits w 5 2 = 2 then return some (.bor dst dst src)
      if bits w 5 2 = 3 then return some (.band dst dst src)
    return none
  | 1, 5 =>
    let offset := bits w 12 1 * 2048 + bits w 8 1 * 1024 + bits w 9 2 * 256 +
      bits w 6 1 * 128 + bits w 7 1 * 64 + bits w 2 1 * 32 + bits w 11 1 * 16 +
      bits w 3 3 * 2
    return some (.jal 0 (sx 12 offset))
  | 1, 6 | 1, 7 =>
    let offset := bits w 12 1 * 256 + bits w 5 2 * 64 + bits w 2 1 * 32 +
      bits w 10 2 * 8 + bits w 3 2 * 2
    let src := 8 + bits w 7 3
    return some (if bits w 13 1 = 0 then .beq src 0 (sx 9 offset) else .bne src 0 (sx 9 offset))
  | 2, 0 => return some (.slli rd rd ci)
  | 2, 2 =>
    let offset := bits w 2 2 * 64 + bits w 12 1 * 32 + bits w 4 3 * 4
    return if rd = 0 then none else some (.lw rd 2 (BitVec.ofNat 64 offset))
  | 2, 3 =>
    let offset := bits w 2 3 * 64 + bits w 12 1 * 32 + bits w 5 2 * 8
    return if rd = 0 then none else some (.load rd 2 8 (BitVec.ofNat 64 offset))
  | 2, 4 =>
    if rd = 0 then return none
    if rs = 0 then return some (.jalr (bits w 12 1) rd 0)
    return some (.add rd (if bits w 12 1 = 0 then 0 else rd) rs)
  | 2, 6 => return some (.sw 2 rs (BitVec.ofNat 64 (bits w 7 2 * 64 + bits w 9 4 * 4)))
  | 2, 7 => return some (.sd 2 rs (BitVec.ofNat 64 (bits w 7 3 * 64 + bits w 10 3 * 8)))
  | _, _ => return none

-- The flush frame uses both signs of C.ADDI16SP. An immediate of zero is reserved.
example : decode16 0x717d = some (.addi 2 2 (-16)) ∧
    decode16 0x6141 = some (.addi 2 2 16) ∧ decode16 0x6101 = none := by decide

-- The scanner forms the tokenizer address with C.ADDI4SPN. Zero is reserved.
example : decode16 0x1808 = some (.addi 10 2 48) ∧ decode16 0x0008 = none := by decide

/-- The compressed arithmetic parcels on the linked direct-push path decode to
an arithmetic shift, an AND, and a subtraction of the specified registers. -/
theorem decode16_direct_push_alu :
    decode16 0x977d = some (.srai 14 14 63) ∧
    decode16 0x8f61 = some (.band 14 14 8) ∧
    decode16 0x8e81 = some (.sub 13 13 8) := by decide

/-- For each nonzero source the compressed indirect jump uses link
register zero or one according to bit 12. Neither the reserved parcel
nor the breakpoint is a jump. Nonzero second sources remain arithmetic. -/
theorem decode16_jump_group :
    decode16 0x8002 = none ∧ decode16 0x9002 = none ∧
    ∀ src : Fin 31,
      let r := src.val + 1
      let w := 0x8002 + 128 * r
      decode16 w = some (.jalr 0 r 0) ∧
      decode16 (w + 0x1000) = some (.jalr 1 r 0) ∧
      decode16 (w + 4) = some (.add r 0 1) ∧
      decode16 (w + 0x1004) = some (.add r r 1) := by decide +kernel

/-- The compressed word group decodes ADDW and SUBW for all 64
compact register pairs and keeps the other two selectors reserved. -/
theorem decode16_word_group :
    ∀ (a b : Fin 8),
      let w := 0x9c01 + 128 * a.val + 4 * b.val
      let dst := 8 + a.val
      let src := 8 + b.val
      decode16 w = some (.subw dst dst src) ∧
      decode16 (w + 32) = some (.addw dst dst src) ∧
      decode16 (w + 64) = none ∧ decode16 (w + 96) = none := by decide +kernel

/-- Opcode 0x2f admits only a doubleword load-reserved with acquire
ordering, zero release bit and zero second source. In particular there
are no store-conditional or read-modify-write effects. -/
theorem decode32_atomic (w : Nat) (opcode : w % 128 = 0x2f) :
    decode32 w = if w / 2^20 = 0x140 ∧ w / 4096 % 8 = 3 then
      some (.lrDaq (w / 128 % 32) (w / 32768 % 32)) else none := by
  have head : bits w 0 7 = 0x2f := by simpa [bits] using opcode
  simp only [decode32, head]
  rfl

/-- Core's Script number serializer shifts left then arithmetically right by
24 bits. Immediate word shifts accept 31 and reject the reserved high bit. -/
theorem decode32_word_shifts :
    decode32 0x0187971b = some (.slliw 14 15 24) ∧
    decode32 0x4187571b = some (.sraiw 14 14 24) ∧
    decode32 0x01f7571b = some (.srliw 14 14 31) ∧
    decode32 0x0387971b = none ∧ decode32 0x4387571b = none ∧
    decode32 0x03f7571b = none := by decide

/-- Core multiplies the shifted output span by the inverse of five.
The adjacent unsupported function codes stay outside the decoder. -/
theorem decode32_mulw :
    decode32 0x02f9093b = some (.mulw 18 18 15) ∧
    decode32 0x02f9193b = none ∧ decode32 0x04f9093b = none := by decide

/-- Core's signature cache shifts a mark into place and an epoch word down
by a register. The word form of SRL stays outside the decoder. -/
theorem decode32_word_register_shifts :
    decode32 0x00f595bb = some (.sllw 11 11 15) ∧
    decode32 0x41a7d7bb = some (.sraw 15 15 26) ∧
    decode32 0x01a7d7bb = none ∧ decode32 0x02f595bb = none := by decide

/-- The disabled-opcode mask uses a register shift and a compressed
AND with one. A negative compressed immediate sign-extends to 64 bits. -/
theorem decode_mask_tests :
    decode32 0x40f757b3 = some (.sra 15 14 15) ∧
    decode32 0x00f757b3 = some (.srl 15 14 15) ∧
    decode32 0x00d494b3 = some (.sll 9 9 13) ∧
    decode16 0x8b85 = some (.andi 15 15 1) ∧
    decode16 0x9b81 = some (.andi 15 15 (-32)) := by decide

/-- Core's Script number reader shifts each byte by a register and joins it
with a compressed OR. The number comparisons use the signed order. The
unused function codes of the two shifts stay outside the decoder. -/
theorem decode_number_forms :
    decode32 0x00d71733 = some (.sll 14 14 13) ∧
    decode16 0x8e59 = some (.bor 12 12 14) ∧
    decode32 0x00fcacb3 = some (.slt 25 25 15) ∧
    decode32 0x40d71733 = none ∧ decode32 0x40fcacb3 = none := by decide

end BtcLean.Impl.Btcd.RiscV
