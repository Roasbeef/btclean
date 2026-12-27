import BtcLean.Impl.ISA.X86.Fetch
import BtcLean.Impl.ISA.X86.Flags

/-!
  # Executing linked x86-64 blocks

  The machine uses long mode, ordinary little-endian memory, a flat data
  segment and the supplied FS base. CET is disabled. A return reads its target
  from the stack. The access obligations for a trace are separate from its
  functional effects.

  Checked claims:
  * A checked symbol decode gives a step fetching from the same memory as
    the data operands and stack.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)

/-- The tracked long-mode state at an instruction boundary. -/
structure State where
  /-- The current instruction pointer. -/
  pc : Word
  /-- Slots 0 through 15 hold GPRs, 16 through 47 hold pairs of
  XMM words and the low bit of slot 48 holds the direction flag. -/
  regs : Nat → Word
  /-- Condition information sufficient for the next observed flag consumer. -/
  flags : Flags
  /-- Instruction, data and stack memory. -/
  mem : Memory
  /-- The thread's segment base for FS-relative loads. -/
  fsBase : Word

/-- Update exactly the selected register. Register zero is RAX. -/
def put (r : Nat → Word) (d : Nat) (v : Word) : Nat → Word :=
  fun i => if i = d then v else r i

/-- A read of an updated register file observes exactly the last write to that index. -/
theorem put_apply (r : Nat → Word) (d : Nat) (v : Word) (i : Nat) :
    put r d v i = if i = d then v else r i := rfl

/-- Add an optional segment base, base register, scaled index and displacement. -/
def addressOf (s : State) (fs : Bool) (base idx : Option Nat) (shift : Nat) (disp : Word) : Word :=
  (if fs then s.fsBase else 0) + ((base.map s.regs).getD 0) +
    (((idx.map s.regs).getD 0) <<< shift) + disp

/-- Read the indicated source. Arithmetic and flag consumers apply the selected
operand width when interpreting the result. The supplied PC is the address
immediately following the instruction. -/
def source (s : State) (wide : Bool) : Operand → Word
  | .reg i => s.regs i
  | .imm v => v
  | .rip d => readLE s.mem (s.pc + d) (if wide then 8 else 4)
  | .mem f b i k d => readLE s.mem (addressOf s f b i k d) (if wide then 8 else 4)

/-- Read a byte operand. Register sources retain their high bits until
the consumer masks or shifts them away. -/
def byteSource (s : State) : Operand → Word
  | .mem f b i k v => readLE s.mem (addressOf s f b i k v) 1
  | .rip disp => readLE s.mem (s.pc + disp) 1
  | a => source s false a

/-- Register writes clear the high half in 32-bit mode. Memory writes change
exactly the encoded width. An immediate cannot be a destination. -/
def write (s : State) (wide : Bool) (dst : Operand) (value : Word) : Option State :=
  match dst with
  | .imm _ => none
  | .rip d => some { s with mem := storeLE (if wide then 8 else 4) s.mem (s.pc + d) value }
  | .reg i => some { s with regs := put s.regs i (resize wide value) }
  | .mem f b i k d =>
    some { s with mem := storeLE (if wide then 8 else 4) s.mem (addressOf s f b i k d) value }

/-- The direction flag follows the sixteen two-word SIMD registers. -/
def dfSlot : Nat := 48

/-- The low bit controls the direction of string instructions. -/
def State.directionFlag (s : State) : Bool := (s.regs dfSlot).getLsbD 0

/-- A completed forward REP STOSQ writes the same little-endian
word across the entire destination. -/
def repeatWord (m : Memory) (addr : Word) (count : Nat) (value : Word) : Memory :=
  fun x =>
    let i := (x - addr).toNat
    if i < 8 * count then (value >>> (8 * (i % 8))).truncate 8 else m x

/-- A completed forward REP STOSD writes the same little-endian
doubleword across the entire destination. -/
def repeatDword (m : Memory) (addr : Word) (count : Nat) (value : Word) : Memory :=
  fun x =>
    let i := (x - addr).toNat
    if i < 4 * count then (value >>> (8 * (i % 4))).truncate 8 else m x

/-- The forward REP MOVSQ model covers disjoint, nonwrapping ranges.
Each source word therefore still has its initial contents at its load. -/
abbrev SeparateWords (src dst : Word) (count : Nat) : Prop :=
  src.toNat + 8 * count ≤ 2 ^ 64 ∧ dst.toNat + 8 * count ≤ 2 ^ 64 ∧
    (src.toNat + 8 * count ≤ dst.toNat ∨ dst.toNat + 8 * count ≤ src.toNat)

/-- Disjoint forward word copies preserve byte order across both endpoints. -/
def copyWords (m : Memory) (src dst : Word) (count : Nat) : Memory :=
  fun x => if (x - dst).toNat < 8 * count then m (src + (x - dst)) else m x

/-- Execute one decoded instruction. A branch using an untracked flag
cannot produce a successor. SSE transfers use two consecutive words.
REP STOSQ and REP MOVSQ require DF clear and a nonwrapping destination.
REP MOVSQ also requires a separate nonwrapping source. -/
def execute (op : Instruction) (n : Nat) (s : State) : Option State :=
  let next := s.pc + BitVec.ofNat 64 n
  let fall := { s with pc := next }
  let discarded := { fall with flags := .unknown }
  let sp := s.regs 4
  match op with
  | .nop | .endbr64 => some fall
  | .notEdx =>
    some { fall with regs := put s.regs 2 (((~~~(s.regs 2)).truncate 32).zeroExtend 64) }
  | .shrDl7 =>
    let bit := ((s.regs 2).truncate 8 >>> 7).zeroExtend 64
    some { fall with
      regs := put s.regs 2 ((s.regs 2 &&& -256) ||| bit)
      flags := .shift bit }
  | .shrEdx19 =>
    let result := resize false (s.regs 2) >>> 19
    some { fall with regs := put s.regs 2 result, flags := .shift result }
  | .shrEcx3 =>
    let result := resize false (s.regs 1) >>> 3
    some { fall with regs := put s.regs 1 result, flags := .shift result }
  | .repMovsq =>
    let count := (s.regs 1).toNat
    let src := s.regs 6
    let dst := s.regs 7
    let advance := BitVec.ofNat 64 (8 * count)
    if s.directionFlag = false ∧ SeparateWords src dst count then
      some { fall with
        regs := put (put (put s.regs 1 0) 6 (src + advance)) 7 (dst + advance)
        mem := copyWords s.mem src dst count }
    else none
  | .repStosq =>
    let count := (s.regs 1).toNat
    let dst := s.regs 7
    if s.directionFlag = false ∧ dst.toNat + 8 * count ≤ 2 ^ 64 then
      some { fall with
        regs := put (put s.regs 1 0) 7 (dst + BitVec.ofNat 64 (8 * count))
        mem := repeatWord s.mem dst count (s.regs 0) }
    else none
  | .repStosd =>
    let count := (s.regs 1).toNat
    let dst := s.regs 7
    if s.directionFlag = false ∧ dst.toNat + 4 * count ≤ 2 ^ 64 then
      some { fall with
        regs := put (put s.regs 1 0) 7 (dst + BitVec.ofNat 64 (4 * count))
        mem := repeatDword s.mem dst count (s.regs 0) }
    else none
  | .mov w d a => write fall w d (source fall w a)
  | .storeWord (.mem f b i k v) r =>
    some { fall with mem := storeLE 2 s.mem (addressOf s f b i k v) (s.regs r) }
  | .storeWord .. => none
  | .storeByte (.mem f b i k v) r =>
    some { fall with mem := storeLE 1 s.mem (addressOf s f b i k v) (s.regs r) }
  | .storeImmByte (.mem f b i k v) val =>
    some { fall with mem := storeLE 1 s.mem (addressOf s f b i k v) (val.zeroExtend 64) }
  | .storeByte .. | .storeImmByte .. => none
  | .storeImmWord (.mem f b i k v) val =>
    some { fall with mem := storeLE 2 s.mem (addressOf s f b i k v) (val.zeroExtend 64) }
  | .storeImmWord .. => none
  | .lockByte conj (.mem f b i k v) r =>
    let addr := addressOf s f b i k v
    let old := readLE s.mem addr 1
    let val := if conj then old &&& s.regs r else old ||| s.regs r
    some { discarded with mem := storeLE 1 s.mem addr val }
  | .addImmByte (.mem f b i k v) imm =>
    let addr := addressOf s f b i k v
    some { discarded with
      mem := storeLE 1 s.mem addr (readLE s.mem addr 1 + imm.zeroExtend 64) }
  | .borStore wide (.mem f b i k v) r =>
    let addr := addressOf s f b i k v
    let width := if wide then 8 else 4
    some { discarded with mem := storeLE width s.mem addr (readLE s.mem addr width ||| s.regs r) }
  | .lockByte .. | .addImmByte .. | .borStore .. => none
  | .pushRbx disp =>
    let value := readLE s.mem (s.regs 3 + disp) 8
    some { fall with regs := put s.regs 4 (sp - 8), mem := storeLE 8 s.mem (sp - 8) value }
  | .pushFrame disp =>
    let value := readLE s.mem (s.regs 5 + disp) 8
    some { fall with regs := put s.regs 4 (sp - 8), mem := storeLE 8 s.mem (sp - 8) value }
  | .push r =>
    some { fall with regs := put s.regs 4 (sp - 8), mem := storeLE 8 s.mem (sp - 8) (s.regs r) }
  | .pushImm v =>
    some { fall with regs := put s.regs 4 (sp - 8), mem := storeLE 8 s.mem (sp - 8) v }
  | .pop d =>
    some { fall with regs := put (put s.regs 4 (sp + 8)) d (readLE s.mem sp 8) }
  | .movdqu d (.mem f b i k v) =>
    let addr := addressOf s f b i k v
    let low := put s.regs (16 + 2*d) (readLE s.mem addr 8)
    some { fall with regs := put low (17 + 2*d) (readLE s.mem (addr + 8) 8) }
  | .movdqu d (.rip disp) =>
    let addr := next + disp
    let low := put s.regs (16 + 2*d) (readLE s.mem addr 8)
    some { fall with regs := put low (17 + 2*d) (readLE s.mem (addr + 8) 8) }
  | .movdqu .. => none
  | .movdqaRip d disp | .movdqaStack d disp | .movdqaFrame d disp =>
    let addr := match op with
      | .movdqaStack .. => sp + disp
      | .movdqaFrame .. => s.regs 5 + disp
      | _ => next + disp
    if addr.toNat % 16 = 0 then
      let low := put s.regs (16 + 2*d) (readLE s.mem addr 8)
      some { fall with regs := put low (17 + 2*d) (readLE s.mem (addr + 8) 8) }
    else none
  | .movups (.mem f b i k v) r =>
    let addr := addressOf s f b i k v
    let low := storeLE 8 s.mem addr (s.regs (16 + 2*r))
    some { fall with mem := storeLE 8 low (addr + 8) (s.regs (17 + 2*r)) }
  | .movaps (.mem f b i k v) r =>
    let addr := addressOf s f b i k v
    if addr.toNat % 16 = 0 then
      let low := storeLE 8 s.mem addr (s.regs (16 + 2*r))
      some { fall with mem := storeLE 8 low (addr + 8) (s.regs (17 + 2*r)) }
    else none
  | .movups .. | .movaps .. => none
  | .movqStore (.mem f b i k v) r =>
    some { fall with mem := storeLE 8 s.mem (addressOf s f b i k v) (s.regs (16 + 2*r)) }
  | .movhps (.mem f b i k v) r =>
    some { fall with mem := storeLE 8 s.mem (addressOf s f b i k v) (s.regs (17 + 2*r)) }
  | .movqStore .. | .movhps .. => none
  | .movdqaReg d r =>
    let low := put s.regs (16 + 2*d) (s.regs (16 + 2*r))
    some { fall with regs := put low (17 + 2*d) (s.regs (17 + 2*r)) }
  | .shufpdOne d r =>
    let low := put s.regs (16 + 2*d) (s.regs (17 + 2*d))
    some { fall with regs := put low (17 + 2*d) (s.regs (16 + 2*r)) }
  | .movq d r =>
    let low := put s.regs (16 + 2*d) (s.regs r)
    some { fall with regs := put low (17 + 2*d) 0 }
  | .punpcklqdq d r =>
    some { fall with regs := put s.regs (17 + 2*d) (s.regs (16 + 2*r)) }
  | .clearXmm d => some { fall with regs := put (put s.regs (16 + 2*d) 0) (17 + 2*d) 0 }
  | .movzx width d (.rip disp) => write fall true (.reg d) (readLE s.mem (next + disp) width)
  | .movzx width d (.mem f b i k v) =>
    write fall true (.reg d) (readLE s.mem (addressOf s f b i k v) width)
  | .movzx width d (.reg i) => write fall true (.reg d)
      ((s.regs i).truncate (8 * width) |>.zeroExtend 64)
  | .movzx .. => none
  | .movsxd d a => write fall true (.reg d) (((source fall false a).truncate 32).signExtend 64)
  | .lea w d (.mem f b i k v) => write fall w (.reg d) (addressOf s f b i k v)
  | .lea w d (.rip disp) => write fall w (.reg d) (next + disp)
  | .lea .. => none
  | .testWord left right =>
    let bits := (s.regs left &&& s.regs right).truncate 16
    some { fall with flags := .logic false (bits.signExtend 64) }
  | .testByte a r =>
    let byte := byteSource fall a
    let bits := (byte &&& s.regs r).truncate 8
    some { fall with flags := .logic false (bits.signExtend 64) }
  | .cmpWord (.mem f b i k v) imm =>
    let val := readLE s.mem (addressOf s f b i k v) 2
    some { fall with flags := .compare true (val <<< 48) (imm.zeroExtend 64 <<< 48) }
  | .cmpWord .. => none
  | .cmpByte a imm =>
    let byte := byteSource fall a
    -- Align both bytes at bit 63 to preserve signed, unsigned and wrapped comparisons.
    some { fall with flags := .compare true (byte <<< 56) (imm.zeroExtend 64 <<< 56) }
  | .cmpByteReg a r =>
    let byte := byteSource fall a
    some { fall with flags := .compare true (byte <<< 56) (s.regs r <<< 56) }
  | .cmpRegByte r a =>
    let byte := byteSource fall a
    some { fall with flags := .compare true (s.regs r <<< 56) (byte <<< 56) }
  | .andByte4 sil =>
    let r := if sil then 6 else 2
    let bit := s.regs r &&& 4
    some { fall with
      regs := put s.regs r ((s.regs r &&& -256) ||| bit)
      flags := .logic false bit }
  | .testRegMask r high mask =>
    let v := if high then s.regs r >>> 8 else s.regs r
    let bits := v.truncate 8 &&& mask
    some { fall with flags := .logic false (bits.signExtend 64) }
  | .testMask (.mem f b i k v) mask =>
    let bits := (readLE s.mem (addressOf s f b i k v) 1).truncate 8 &&& mask
    some { fall with flags := .logic false (bits.signExtend 64) }
  | .testMask .. => none
  | .setcc cc d =>
    match s.flags.test cc with
    | none => none
    | some bit =>
      let val : Word := if bit then 1 else 0
      match d with
      | .reg i => some { fall with regs := put s.regs i (s.regs i &&& ~~~255 ||| val) }
      | .mem f b i k v => some { fall with mem := storeLE 1 s.mem (addressOf s f b i k v) val }
      | _ => none
  | .bor wide d r =>
    let val := resize wide (s.regs d ||| s.regs r)
    some { fall with regs := put s.regs d val, flags := .logic wide val }
  | .borImm wide d v =>
    let val := resize wide (s.regs d ||| v)
    some { fall with regs := put s.regs d val, flags := .logic wide val }
  | .orByte d r =>
    let val := s.regs d ||| (s.regs r &&& 255)
    some { fall with
      regs := put s.regs d val
      flags := .logic false ((val.truncate 8).signExtend 64) }
  | .test w a b => some { fall with flags := .logic w (source fall w a &&& source fall w b) }
  | .cmp w a b => some { fall with flags := .compare w (source fall w a) (source fall w b) }
  | .bt r bit => some { fall with flags := .bit ((s.regs r).getLsbD bit) }
  | .btReg base index =>
    let bit := (s.regs index).toNat % 64
    some { fall with flags := .tested ((s.regs base).getLsbD bit) s.flags.zero }
  | .btReg32 base index =>
    let bit := (s.regs index).toNat % 32
    some { fall with flags := .tested ((s.regs base).getLsbD bit) s.flags.zero }
  | .cmova32 d r => do
    -- A false 32-bit CMOV keeps the low 32 bits and clears the upper half.
    let val := if ← s.flags.test 7 then s.regs r else s.regs d
    write fall false (.reg d) val
  | .cmov32 cc d r => do
    let val := if ← s.flags.test cc then s.regs r else s.regs d
    write fall false (.reg d) val
  | .cmov cc d a => do
    if ← s.flags.test cc then write fall true (.reg d) (source fall true a) else some fall
  | .add w d a =>
    let x := source fall w d
    let sum := x + source fall w a
    let carry := decide ((resize w sum).toNat < (resize w x).toNat)
    write { fall with flags := .bit carry } w d sum
  | .sub w d a =>
    let x := source fall w d
    let y := source fall w a
    write { fall with flags := .compare w x y } w d (x - y)
  | .xor w d a =>
    let result := source fall w d ^^^ source fall w a
    write { fall with flags := .logic w result } w d result
  | .band w d a =>
    let value := source fall w d &&& source fall w a
    write { fall with flags := .logic w value } w d value
  | .neg w d =>
    let x := source fall w d
    write { fall with flags := .compare w 0 x } w d (-x)
  | .sbb d r => do
    let borrow : Word := if ← s.flags.test 2 then 1 else 0
    return { discarded with regs := put s.regs d (s.regs d - (s.regs r + borrow)) }
  | .sbb32 d r => do
    let borrow : Word := if ← s.flags.test 2 then 1 else 0
    write discarded false (.reg d) (s.regs d - (s.regs r + borrow))
  | .notReg d => some { fall with regs := put s.regs d (~~~(s.regs d)) }
  | .not32 d => write fall false (.reg d) (~~~(s.regs d))
  | .dec w d =>
    let result := resize w (source fall w d - 1)
    write { fall with flags := .shift result } w d result
  | .shl d k => write discarded true d (source fall true d <<< k)
  | .sar d k => write discarded true d ((source fall true d).sshiftRight k)
  | .shlCl d =>
    let k := (s.regs 1).toNat % 64
    let result := s.regs d <<< k
    let flags := if k = 0 then s.flags else Flags.shift result
    some { fall with regs := put s.regs d result, flags := flags }
  | .shl32Cl d =>
    let k := (s.regs 1).toNat % 32
    let result := resize false (resize false (s.regs d) <<< k)
    let flags := if k = 0 then s.flags else Flags.shift result
    some { fall with regs := put s.regs d result, flags := flags }
  | .rolCl d =>
    -- The rotation leaves the upper bytes of the register. Its carry is not tracked.
    let low := ((s.regs d).truncate 8).rotateLeft ((s.regs 1).toNat % 8)
    some { discarded with regs := put s.regs d ((s.regs d &&& -256) ||| low.zeroExtend 64) }
  | .shrCl d =>
    let k := (s.regs 1).toNat % 64
    let result := s.regs d >>> k
    let flags := if k = 0 then s.flags else Flags.shift result
    some { fall with regs := put s.regs d result, flags := flags }
  | .shrOne32 d =>
    let result := resize false (s.regs d) >>> 1
    some { fall with regs := put s.regs d result, flags := .shift result }
  | .shl32 d k => write discarded false (.reg d) (s.regs d <<< k)
  | .shr32 d k =>
    let result := resize false (s.regs d) >>> k
    let flags := if k = 0 then s.flags else Flags.shift result
    some { fall with regs := put s.regs d result, flags := flags }
  | .shr d k =>
    let result := source fall true d >>> k
    let flags := if k = 0 then s.flags else Flags.shift result
    write { fall with flags := flags } true d result
  | .inc w d => write discarded w d (source fall w d + 1)
  | .jcc cc disp => do
    let take ← s.flags.test cc
    return { s with pc := if take then next + BitVec.ofInt 64 disp else next }
  | .imul d a =>
    some { discarded with regs := put s.regs d (s.regs d * s.regs a) }
  | .imulImm w d a imm => write discarded w (.reg d) (source fall w a * imm)
  | .imulR12d imm =>
    let product := (s.regs 12).truncate 32 * imm
    some { discarded with regs := put s.regs 12 (product.zeroExtend 64) }
  | .jmpMem (.mem f b i k v) =>
    some { s with pc := readLE s.mem (addressOf s f b i k v) 8 }
  | .jmpMem (.rip d) => some { s with pc := readLE s.mem (next + d) 8 }
  | .jmpMem .. => none
  | .jmpReg target => some { s with pc := s.regs target }
  | .jmp disp => some { s with pc := next + BitVec.ofInt 64 disp }
  | .movqStack src disp =>
    some { fall with mem := storeLE 8 s.mem (sp + disp) (s.regs (16 + 2 * src)) }
  | .callReg target =>
    some { s with
      pc := s.regs target
      regs := put s.regs 4 (sp - 8)
      mem := storeLE 8 s.mem (sp - 8) next }
  | .callRcx =>
    some { s with
      pc := s.regs 1
      regs := put s.regs 4 (sp - 8)
      mem := storeLE 8 s.mem (sp - 8) next }
  | .callTable =>
    some { s with
      pc := readLE s.mem (s.regs 0) 8
      regs := put s.regs 4 (sp - 8)
      mem := storeLE 8 s.mem (sp - 8) next }
  | .callSlot disp =>
    some { s with
      pc := readLE s.mem (s.regs 0 + disp) 8
      regs := put s.regs 4 (sp - 8)
      mem := storeLE 8 s.mem (sp - 8) next }
  | .call disp =>
    some { s with
      pc := next + BitVec.ofInt 64 disp
      regs := put s.regs 4 (sp - 8)
      mem := storeLE 8 s.mem (sp - 8) next }
  | .ret => some { s with pc := readLE s.mem sp 8, regs := put s.regs 4 (sp + 8) }

-- MOVQ clears the old high lane. Unpacking uses the original source even on aliasing.
example (s : State) :
    let load := execute (.movq 15 1) 5 s
    let copy := load.bind (execute (.punpcklqdq 15 15) 5)
    let other := execute (.punpcklqdq 15 14) 5 s
    load.map (·.regs 46) = some (s.regs 1) ∧ load.map (·.regs 47) = some 0 ∧
    copy.map (·.regs 46) = some (s.regs 1) ∧ copy.map (·.regs 47) = some (s.regs 1) ∧
    other.map (·.regs 46) = some (s.regs 46) ∧ other.map (·.regs 47) = some (s.regs 44) ∧
    other.map (·.flags) = some s.flags ∧ other.map (·.mem) = some s.mem :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- DECL ignores the high half and permits a zero test. No new carry is inferred.
example : let s : State := ⟨0, fun _ => 0x100000001, .bit true, fun _ => 0, 0⟩
    let t := execute (.dec false (.reg 2)) 2 s
    t.map (·.regs 2) = some 0 ∧ (t.bind fun u => u.flags.test 5) = some false ∧
      (t.bind fun u => u.flags.test 2) = none := by decide +kernel

-- A 32-bit product, complement and shift clear the high half.
example : let s : State := ⟨0, fun _ => 0x180000003, .unknown, fun _ => 0, 0⟩
    (execute (.imulImm false 2 (.reg 2) 0xaaaaaaab) 6 s).map (·.regs 2) = some 0x80000001 ∧
    (execute (.not32 6) 2 s).map (·.regs 6) = some 0x7ffffffc ∧
    (execute (.shr32 3 14) 3 s).map (·.regs 3) = some 0x20000 ∧
    (execute (.shl32 3 7) 3 s).map (·.regs 3) = some 0x180 := by decide +kernel

-- SHUFPD reads both original words, also when the operands are the same register.
example (s : State) : let t := execute (.shufpdOne 1 1) 5 s
    t.map (·.regs 18) = some (s.regs 19) ∧ t.map (·.regs 19) = some (s.regs 18) := ⟨rfl, rfl⟩

-- TESTW reads bit 15 as the sign. MOVW changes precisely the two requested bytes.
example : let s : State := ⟨0, fun _ => 0x18001, .unknown, fun _ => 0xff, 0⟩
    let addr := Operand.mem false none none 0 1
    let t := execute (.storeWord addr 0) 3 s
    ((execute (.testWord 0 0) 3 s).bind fun u => u.flags.test 8) = some true ∧
      t.map (fun u => readLE u.mem 0 4) = some 0xff8001ff ∧
      ((t.bind (execute (.cmpWord addr 1) 4)).bind fun u => u.flags.test 12) = some true ∧
      ((t.bind (execute (.cmpWord addr 1) 4)).bind fun u => u.flags.test 2) = some false := by
  decide +kernel

-- A locked AND changes one byte. A rotation of -2 in DL clears the selected bit.
example : let s : State := ⟨0, fun i => if i = 1 then 11 else 0x1fe, .unknown, fun _ => 0xff, 0⟩
    let t := execute (.rolCl 2) 2 s
    let u := t.bind (execute (.lockByte true (.mem false none none 0 1) 2) 4)
    t.map (·.regs 2) = some 0x1f7 ∧ u.map (fun u => readLE u.mem 0 4) = some 0xfffff7ff ∧
      (execute (.shl32Cl 1) 2 s).map (·.regs 1) = some 0x5800 ∧
      (execute (.btReg32 2 1) 3 s).bind (fun u => u.flags.test 2) = some false := by
  decide +kernel

-- A 32-bit ADD can carry even when its 64-bit counterpart would fit.
example : let s : State := ⟨0, fun _ => 0xffffffff, .unknown, fun _ => 0, 0⟩
    ((execute (.add false (.reg 0) (.imm 1)) 3 s).bind fun t => t.flags.test 2) = some true ∧
    ((execute (.add true (.reg 0) (.imm 1)) 4 s).bind fun t => t.flags.test 2) = some false := by
  decide

/-- Fetch and execute one instruction at RIP using at most 15 bytes. -/
def step (s : State) : Option State := do
  let (op, n) ← firstDecode (parcels s.mem s.pc) 15
  execute op n s

/-- A symbol-relative decode gives the same result as fetching at the PC
and executing the operation in the current machine state. -/
theorem step_of_decodeAt {base : Word} {code : Array (BitVec 8)} {m : Memory}
    {off n : Nat} {op : Instruction} (hm : Mapped base code m)
    (dec : decodeAt code off = some (op, n)) (r : Nat → Word) (f : Flags) (fs : Word) :
    step ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ =
      execute op n ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ := by
  simp only [step, fetch_of_decodeAt hm dec]
  rfl

end BtcLean.Impl.ISA.X86
