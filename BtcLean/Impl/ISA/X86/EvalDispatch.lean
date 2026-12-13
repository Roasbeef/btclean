import BtcLean.Impl.ISA.X86.EvalVersion
import BtcLean.Impl.ISA.Dispatch

/-!
  # The x86-64 small-number dispatch in EvalScript

  The interpreter subtracts 79 from the opcode, checks the unsigned
  index, then adds a signed displacement to the table address.
  Index one belongs to OP_RESERVED.

  Checked claims:
  * OP_1NEGATE and OP_1 through OP_16 select the same handler.
  * Both direct calls use the linked helpers and push their return PCs.
-/

namespace BtcLean.Impl.ISA.X86.Eval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

private def entry := isa_region coreAMD64EvalScript 1094 1174

/-- The bytes from the small-number index calculation through the stack call. -/
def dispatch := entry.val

/-- The cached dispatch starts at offset 1094 of the pinned interpreter. -/
theorem dispatch_eq : dispatch = region coreAMD64EvalScript 1094 1174 := entry.property

/-- The loaded addresses of the table and both direct calls share the interpreter bias. -/
theorem destinations (bias : Word) :
    let site := bias + coreAMD64EvalScriptBase + 1094
    site + 0x45e312 = bias + coreAMD64EvalDispatchBase ∧
    site + -0x726 = bias + coreAMD64ScriptNumBase ∧
    site + -0x1f76 = bias + coreAMD64StackMoveBase := by
  simp only [BitVec.add_assoc]
  exact ⟨rfl, rfl, rfl⟩

variable {p : Permissions} {m : Memory} {r : Nat → Word} {base fs : Word} {f : Flags}

private theorem offset {a : Word} {i : Nat}
    (tab : Mapped a coreAMD64EvalDispatch m) (limit : i ≤ 17) (valid : i ≠ 1) :
    readLE m (a + BitVec.ofNat 64 (4 * i)) 4 = 0xffba2160 := by
  have inside : 4 * i + 4 ≤ coreAMD64EvalDispatch.size := by
    change 4 * i + 4 ≤ 432
    omega
  rw [dispatch_offset tab (by decide +kernel) inside]
  interval_cases i <;> first | contradiction | decide +kernel

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

private theorem index (i : Nat) (limit : i ≤ 17) :
    ((BitVec.ofNat 64 (79 + i) + -79).truncate 32).zeroExtend 64 <<< 2 =
      BitVec.ofNat 64 (4 * i) := by
  interval_cases i <;> decide

/-- For a small-number opcode in RSI, the linked indirect jump reaches
the shared handler and leaves all registers except RAX and RDX intact. -/
theorem jumpNumber {i : Nat} (limit : i ≤ 17) (valid : i ≠ 1)
    (code : Mapped base dispatch m)
    (tab : Mapped (base + 0x45e312#64) coreAMD64EvalDispatch m)
    (read : UserSpan p.readable (base + 0x45e312#64 + BitVec.ofNat 64 (4 * i)) 4)
    (op : r 6 = BitVec.ofNat 64 (79 + i))
    (ex : UserSpan p.executable base dispatch.size) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 1138 ∧ t.mem = m ∧ t.fsBase = fs ∧
      ∀ j, j ≠ 0 → j ≠ 2 → t.regs j = r j) := by
  x86_block code
  rw [op]
  simp only [zeroAdd]
  rw [ite_eq_right (by interval_cases i <;> decide)]
  x86_block code
  simp only [zeroAdd]
  rw [index i limit]
  have addZero (x : Word) : x + 0 = x := BitVec.add_zero x
  simp only [addZero, ← BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨read, ?_⟩
  rw [offset tab limit valid]
  rw [BitVec.add_comm _ base, BitVec.add_assoc]
  have bound : 1138 < dispatch.size := by decide +kernel
  refine ⟨(ex.2 1138 bound).1, _, .refl, rfl, rfl, rfl, ?_⟩
  intro j a b
  simp [put_apply, a, b]

/-- The handler passes a pointer to a temporary vector in RDI and
the signed number in RSI. CALL pushes the exact return word. -/
theorem callNumber {i : Nat} (limit : i ≤ 17) (valid : i ≠ 1)
    (code : Mapped base dispatch m)
    (tab : Mapped (base + 0x45e312#64) coreAMD64EvalDispatch m)
    (read : UserSpan p.readable (base + 0x45e312#64 + BitVec.ofNat 64 (4 * i)) 4)
    (op : r 6 = BitVec.ofNat 64 (79 + i))
    (write : UserSpan p.writable (r 4 - 8) 8)
    (target : (base + -0x726).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base dispatch.size) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + -0x726 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 - 8 ∧
      t.regs 3 = r 5 + -1488 ∧ t.regs 7 = r 5 + -1488 ∧
      t.regs 6 = BitVec.ofNat 64 i - 1 ∧
      t.mem = storeLE 8 m (r 4 - 8) (base + 1159) ∧
      ∀ j, j ≠ 0 → j ≠ 2 → j ≠ 3 → j ≠ 4 → j ≠ 6 → j ≠ 7 → t.regs j = r j) := by
  obtain ⟨pc, ⟨addr, regs, flags, heap, tls⟩, path, dest, same, thread, keep⟩ :=
    jumpNumber (fs := fs) (f := f) limit valid code tab read op ex
  dsimp only at dest same thread keep
  subst addr heap tls
  refine ⟨pc, ?_⟩
  suffices h : CheckedArrives p ⟨base + 1138, regs, flags, m, fs⟩ _ by
    obtain ⟨_, t, steps, done⟩ := h
    exact ⟨t, path.trans steps, done⟩
  x86_block code
  rw [keep 4 (by decide) (by decide), keep 5 (by decide) (by decide),
    keep 6 (by decide) (by decide), op]
  simp only [zeroAdd]
  refine ⟨write, target, _, .refl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
  · let x := BitVec.ofNat 64 (79 + i) - 80
    change (((x.truncate 32).zeroExtend 64).truncate 32).signExtend 64 = BitVec.ofNat 64 i - 1
    unfold x
    interval_cases i <;> decide
  · intro j a b c d e g
    simp [put_apply, c, d, e, g, keep j a b]

/-- After serialization, the next linked call passes the stack from
the frame in RDI and the temporary vector from RBX in RSI. -/
theorem callMove (code : Mapped base dispatch m)
    (read : UserSpan p.readable (r 5 + -1680) 8)
    (write : UserSpan p.writable (r 4 - 8) 8)
    (target : (base + -0x1f76).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base dispatch.size) :
    CheckedArrives p ⟨base + 1159, r, f, m, fs⟩ (fun t =>
      t.pc = base + -0x1f76 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 - 8 ∧
      t.regs 7 = readLE m (r 5 + -1680) 8 ∧ t.regs 6 = r 3 ∧
      t.mem = storeLE 8 m (r 4 - 8) (base + 1174) ∧
      ∀ j, j ≠ 4 → j ≠ 6 → j ≠ 7 → t.regs j = r j) := by
  x86_block code
  simp only [zeroAdd]
  refine ⟨read, write, target, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro j a b c
  simp [put_apply, a, b, c]

end BtcLean.Impl.ISA.X86.Eval
