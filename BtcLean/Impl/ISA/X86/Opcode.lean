import BtcLean.Impl.ISA.X86.Tactic
import BtcLean.Impl.ISA.X86.Boundaries
import BtcLean.Impl.ISA.Region
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.Btcd.RiscV.Text

/-!
  # Opcode destinations in the x86-64 btcd dispatcher

  The linked Go code reads an absolute address from an array of 256
  pointers. The instruction starts come from a linear decode of the
  entire function, including padding.

  Checked claims:
  * All local branches and all 256 pointers land at decoded starts.
  * The only indirect jump uses the scaled byte index in RDX and base R8.
  * Every byte selects its mapped low canonical target in a checked trace.
  * OP_0 has a distinct handler from the one shared by OP_1 through OP_16.
-/

namespace BtcLean.Impl.ISA.X86.Opcode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped text)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 65536

/-- Read the absolute target at an opcode index in the pinned dispatch table. -/
def target (i : Nat) : Word :=
  readLE (text 0#64 (region btcdAMD64OpcodeTargets (8 * i) 8)) 0#64 8

open BtcLean.Impl.ISA.RV64 (Permissions)

-- Consume eight bytes at a time to avoid reducing thousands of array lookups.
private def pointers (ok : Word → Bool) : Nat → List (BitVec 8) → Bool
  | 0, bytes => bytes.isEmpty
  | n + 1, bytes =>
    ok (readLE (text 0#64 (bytes.take 8).toArray) 0#64 8) &&
      pointers ok n (bytes.drop 8)

/-- Decode the dispatcher, check direct jumps and every indexed destination,
and report the instruction count and the offsets of the indirect jumps. -/
def boundaries : Option (Nat × List Nat) := do
  let code := btcdAMD64DispatchOpcode
  let ops ← sweep code 0 code.size
  let mut starts := 0
  for (off, _, _) in ops do
    starts := starts ||| (1 <<< off)
  let mut jumps := []
  for (off, next, op) in ops do
    match op with
    | .jmpReg .. => failure
    | .jmpMem a =>
      guard (a == .mem false (some 8) (some 2) 3 0)
      jumps := off :: jumps
    | .jmp d | .jcc _ d =>
      let dst := Int.ofNat next + d
      guard (0 ≤ dst && starts.testBit dst.toNat)
    | _ => pure ()
  guard (btcdAMD64OpcodeTargets.size == 256 * 8)
  guard (pointers (fun pc =>
    let off := (pc - btcdAMD64DispatchOpcodeBase).toNat
    off < code.size && starts.testBit off) 256 btcdAMD64OpcodeTargets.toList)
  return (ops.length, jumps)

/-- All 853 instructions decode, every direct and indexed jump lands on
an instruction start and the sole indexed jump is at offset 57. -/
theorem checked_boundaries : boundaries = some (853, [57]) := by
  decide +kernel

private theorem pointer {ok : Word → Bool} {n i : Nat} {bytes : List (BitVec 8)}
    (all : pointers ok n bytes = true) (hi : i < n) :
    ok (readLE (text 0#64 ((bytes.drop (8 * i)).take 8).toArray) 0#64 8) = true := by
  induction n generalizing bytes i with
  | zero => omega
  | succ n ih =>
    rw [pointers] at all
    have pair := Bool.and_eq_true_iff.mp all
    cases i with
    | zero => exact pair.1
    | succ i =>
      rw [Nat.mul_succ, Nat.add_comm, ← List.drop_drop]
      exact ih pair.2 (by omega)

/-- Every absolute pointer fits in the low canonical user address space. -/
theorem target_low {i : Nat} (hi : i < 256) : (target i).toNat < 2 ^ 47 := by
  have all : pointers (fun pc => decide (pc.toNat < 2 ^ 47)) 256
      btcdAMD64OpcodeTargets.toList = true := by decide +kernel
  exact of_decide_eq_true (pointer all hi)

/-- An installed table supplies precisely the pinned target at each byte index. -/
theorem read_target {m : Memory} (tab : Mapped btcdAMD64OpcodeTargetsBase btcdAMD64OpcodeTargets m)
    {i : Nat} (hi : i < 256) :
    readLE m (btcdAMD64OpcodeTargetsBase + BitVec.ofNat 64 (8 * i)) 8 = target i := by
  have mapped := region_mapped tab (8 * i) 8
  have size : (region btcdAMD64OpcodeTargets (8 * i) 8).size = 8 := by
    apply region_size
    change 8 * i + 8 ≤ 2048
    omega
  have byte (n : Nat) (hn : n < 8) :
      m (btcdAMD64OpcodeTargetsBase + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 n) =
      text 0#64 (region btcdAMD64OpcodeTargets (8 * i) 8) (0#64 + BitVec.ofNat 64 n) := by
    rw [mapped n (by omega)]
    have bound : n < 2 ^ 64 := by omega
    rw [text, BitVec.zero_add, BitVec.sub_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    simp [size, hn]
  simp only [target, readLE]
  rw [byte 0 (by decide), byte 1 (by decide), byte 2 (by decide), byte 3 (by decide),
    byte 4 (by decide), byte 5 (by decide), byte 6 (by decide), byte 7 (by decide)]

/-- The zero and positive constants select their respective handlers. -/
theorem constant_targets : target 0 = btcdAMD64DispatchOpcodeBase + 61 ∧
    ∀ i : Fin 16, target (81 + i.val) = btcdAMD64DispatchOpcodeBase + 463 := by
  decide +kernel

/-- The checked dispatch reads a single opcode and the indexed pointer.
Only the opcode and table base registers change. -/
theorem jump {m : Memory} {r : Nat → Word} {fs : Word} {f : Flags} {p : Permissions}
    (code : Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode m)
    (ex : UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (tab : Mapped btcdAMD64OpcodeTargetsBase btcdAMD64OpcodeTargets m)
    (record : UserSpan p.readable (r 3) 1)
    (table : UserSpan p.readable (btcdAMD64OpcodeTargetsBase +
      BitVec.ofNat 64 (8 * (m (r 3)).toNat)) 8) :
    CheckedArrives p ⟨btcdAMD64DispatchOpcodeBase + 47, r, f, m, fs⟩ (fun t =>
      t.pc = target (m (r 3)).toNat ∧ t.mem = m ∧ t.flags = f ∧ t.fsBase = fs ∧
      t.regs 2 = (m (r 3)).zeroExtend 64 ∧ t.regs 8 = btcdAMD64OpcodeTargetsBase ∧
      ∀ j, j ≠ 2 → j ≠ 8 → t.regs j = r j) := by
  x86_block code
  have zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add _
  have addZero (x : Word) : x + 0 = x := BitVec.add_zero _
  simp only [zeroAdd, addZero, BtcLean.Impl.Btcd.RiscV.readByte, ← BitVec.add_assoc]
  have base : btcdAMD64DispatchOpcodeBase + 47#64 + 3#64 + 7#64 + 3673607 =
      btcdAMD64OpcodeTargetsBase := by decide
  have scale (x : BitVec 8) : x.zeroExtend 64 <<< 3 = BitVec.ofNat 64 (8 * x.toNat) := by
    rw [Nat.mul_comm, BitVec.ofNat_mul, BitVec.shiftLeft_eq_mul_twoPow]
    have width : x.zeroExtend 64 = BitVec.ofNat 64 x.toNat := by
      apply BitVec.eq_of_toNat_eq
      simp
    rw [width]
    rfl
  rw [base, scale]
  refine ⟨record, table, ?_⟩
  rw [read_target tab (m (r 3)).isLt]
  refine ⟨target_low (m (r 3)).isLt, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro j h₂ h₈
  simp only [put_apply, h₂, h₈, ↓reduceIte]

end BtcLean.Impl.ISA.X86.Opcode
