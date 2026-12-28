import BtcLean.Impl.ISA.X86.LoopLeaf

/-!
  # Every opcode function that btcd's x86-64 dispatcher calls

  42 opcodes have a function that takes the opcode record, the pushed bytes and
  the engine. 11 opcodes call a method of the main stack with a number. The two
  tables list the blocks and the functions. The kernel checks them against the
  linked image.

  Checked claims:
  * If the function of an opcode in one of the tables does what the Script rule
    says, then the dispatcher does so for this opcode.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)

set_option maxRecDepth 100000

/-- The opcodes with a function of their own: the opcode, the offset of its
block, the size of the NOP before the call and the address of its function. -/
def opcodeSites : List (Nat × Nat × Nat × Word) :=
  [(99, 495, 0, 0x792640), (100, 524, 2, 0x792760), (107, 954, 0, 0x792fe0),
    (108, 983, 0, 0x793140), (115, 1156, 0, 0x7932a0), (121, 1324, 2, 0x7934a0),
    (122, 1355, 3, 0x7936c0), (130, 1454, 0, 0x793780), (135, 1483, 3, 0x793880),
    (136, 1515, 3, 0x793a40), (139, 1626, 0, 0x793ae0), (140, 1655, 0, 0x793b80),
    (143, 1684, 0, 0x793c20), (144, 1713, 0, 0x793cc0), (145, 1742, 0, 0x793d60),
    (146, 1771, 3, 0x793e20), (147, 1803, 3, 0x793ec0), (148, 1835, 3, 0x793f80),
    (154, 1946, 0, 0x794040), (155, 1975, 0, 0x794120), (156, 2004, 0, 0x794200),
    (157, 2033, 0, 0x7942e0), (158, 2062, 0, 0x794380), (159, 2091, 3, 0x794460),
    (160, 2123, 3, 0x794540), (161, 2155, 3, 0x794620), (162, 2187, 3, 0x794700),
    (163, 2219, 3, 0x7947e0), (164, 2251, 3, 0x7948c0), (165, 2283, 3, 0x7949a0),
    (166, 2315, 3, 0x794aa0), (167, 2347, 3, 0x794c40), (168, 2379, 3, 0x794e20),
    (169, 2411, 3, 0x795000), (170, 2443, 3, 0x7951a0), (172, 2520, 0, 0x795380),
    (173, 2549, 0, 0x795fa0), (174, 2578, 0, 0x796560), (175, 2607, 0, 0x7975e0),
    (177, 2636, 2, 0x792980), (178, 2667, 3, 0x792c80), (186, 2818, 0, 0x796040)]

/-- The opcodes that call a method of the main stack: the opcode, the number,
the offset of the block and the address of the method. -/
def stackSites : List (Nat × Nat × Nat × Word) :=
  [(109, 2, 1012, 0x79f380), (110, 2, 1036, 0x79f440), (111, 3, 1060, 0x79f440),
    (112, 2, 1084, 0x79f9a0), (113, 2, 1108, 0x79f660), (114, 2, 1132, 0x79f800),
    (117, 1, 1222, 0x79f380), (118, 1, 1246, 0x79f440), (120, 1, 1300, 0x79f9a0),
    (123, 1, 1387, 0x79f660), (124, 1, 1411, 0x79f800)]

private theorem opcode_blocks : ∀ e ∈ opcodeSites, leaf (UInt8.ofNat e.1) = e.2.1 ∧
    Has e.2.1 (23 + e.2.2.1) (opcodeBlock e.2.1 e.2.2.1 e.2.2.2) ∧
    Resumes (e.2.1 + 23 + e.2.2.1) 0 ∧ e.2.2.2.toNat < 2 ^ 47 ∧
    (btcdAMD64DispatchOpcodeBase + word (e.2.1 + 23 + e.2.2.1)).toNat < 2 ^ 47 := by
  decide +kernel

private theorem stack_blocks : ∀ e ∈ stackSites, leaf (UInt8.ofNat e.1) = e.2.2.1 ∧
    Has e.2.2.1 18 (stackBlock e.2.2.1 e.2.1 e.2.2.2) ∧ Resumes (e.2.2.1 + 18) 0 ∧
    e.2.2.2.toNat < 2 ^ 47 ∧ e.2.1 < 2 ^ 32 ∧
    (btcdAMD64DispatchOpcodeBase + word (e.2.2.1 + 18)).toNat < 2 ^ 47 := by
  decide +kernel

variable {j : Job} {lib : Library} {op : UInt8} {off n k : Nat} {fn : Word}

/-- The block of an opcode of the first table. -/
theorem opcode_site (site : (op.toNat, off, n, fn) ∈ opcodeSites) :
    CallBlock j op off (off + 23 + n) fn opcodeArgs (· 0) := by
  obtain ⟨at_, call, leave, low, back⟩ := opcode_blocks _ site
  rw [UInt8.ofNat_toNat] at at_
  dsimp only at at_ call leave low back
  refine ⟨at_, back, fun v s same here code => ?_, fun sp g s runs _ =>
    ⟨by rw [runs.pc]; exact back, s, .refl, _, 0, leave, runs, rfl, rfl⟩⟩
  subst same
  obtain ⟨vm, rec, ptr, len, cap⟩ := here.args
  exact arrives_mono (opcode_run call code.2.2 code.1 here.run here.link low)
    fun t ⟨enters, rax, rbx, rcx, rdi, rsi⟩ => ⟨enters, rax.trans rec, rbx.trans ptr,
      rcx.trans len, rdi.trans cap, rsi.trans vm⟩

/-- The same for the second table. The method only gets the main stack. -/
theorem stack_site (site : (op.toNat, k, off, fn) ∈ stackSites) :
    CallBlock j op off (off + 18) fn (stackArgs k) (· 0) := by
  obtain ⟨at_, call, leave, low, small, back⟩ := stack_blocks _ site
  rw [UInt8.ofNat_toNat] at at_
  dsimp only at at_ call leave low small back
  refine ⟨at_, back, fun v s same here code => ?_, fun sp g s runs _ =>
    ⟨by rw [runs.pc]; exact back, s, .refl, _, 0, leave, runs, rfl, rfl⟩⟩
  exact arrives_mono (stack_run call code.2.2 code.1 here.run here.link low here.engine small)
    fun t ⟨enters, rax, rbx⟩ => ⟨enters, rax.trans (congrArg (· + 288) here.args.1), rbx⟩

/-- The dispatcher does what the Script rule says for an opcode of the first
table if the function of the opcode does. -/
theorem dispatch_opcode (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (site : (op.toNat, off, n, fn) ∈ opcodeSites) (run : Handles j lib fn opcodeArgs op) :
    Handles (j.under 112) lib btcdAMD64DispatchOpcodeBase dispatchArgs op :=
  dispatch_call known (opcode_site site) run

/-- The same for the second table. -/
theorem dispatch_stack (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (site : (op.toNat, k, off, fn) ∈ stackSites) (run : Handles j lib fn (stackArgs k) op) :
    Handles (j.under 112) lib btcdAMD64DispatchOpcodeBase dispatchArgs op :=
  dispatch_call known (stack_site site) run

end BtcLean.Impl.ISA.X86.Loop
