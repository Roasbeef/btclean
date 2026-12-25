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
  [(99, 495, 0, 0x78f620), (100, 524, 2, 0x78f740), (107, 954, 0, 0x78ffc0),
    (108, 983, 0, 0x790120), (115, 1156, 0, 0x790280), (121, 1324, 2, 0x790480),
    (122, 1355, 3, 0x7906a0), (130, 1454, 0, 0x790760), (135, 1483, 3, 0x790860),
    (136, 1515, 3, 0x790a20), (139, 1626, 0, 0x790ac0), (140, 1655, 0, 0x790b60),
    (143, 1684, 0, 0x790c00), (144, 1713, 0, 0x790ca0), (145, 1742, 0, 0x790d40),
    (146, 1771, 3, 0x790e00), (147, 1803, 3, 0x790ea0), (148, 1835, 3, 0x790f60),
    (154, 1946, 0, 0x791020), (155, 1975, 0, 0x791100), (156, 2004, 0, 0x7911e0),
    (157, 2033, 0, 0x7912c0), (158, 2062, 0, 0x791360), (159, 2091, 3, 0x791440),
    (160, 2123, 3, 0x791520), (161, 2155, 3, 0x791600), (162, 2187, 3, 0x7916e0),
    (163, 2219, 3, 0x7917c0), (164, 2251, 3, 0x7918a0), (165, 2283, 3, 0x791980),
    (166, 2315, 3, 0x791a80), (167, 2347, 3, 0x791c20), (168, 2379, 3, 0x791e00),
    (169, 2411, 3, 0x791fe0), (170, 2443, 3, 0x792180), (172, 2520, 0, 0x792360),
    (173, 2549, 0, 0x792f80), (174, 2578, 0, 0x793540), (175, 2607, 0, 0x7945c0),
    (177, 2636, 2, 0x78f960), (178, 2667, 3, 0x78fc60), (186, 2818, 0, 0x793020)]

/-- The opcodes that call a method of the main stack: the opcode, the number,
the offset of the block and the address of the method. -/
def stackSites : List (Nat × Nat × Nat × Word) :=
  [(109, 2, 1012, 0x79c360), (110, 2, 1036, 0x79c420), (111, 3, 1060, 0x79c420),
    (112, 2, 1084, 0x79c980), (113, 2, 1108, 0x79c640), (114, 2, 1132, 0x79c7e0),
    (117, 1, 1222, 0x79c360), (118, 1, 1246, 0x79c420), (120, 1, 1300, 0x79c980),
    (123, 1, 1387, 0x79c640), (124, 1, 1411, 0x79c7e0)]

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

variable {j : Job} {lib : Library} {op : UInt8} {off n k : Nat} {fn : Word} {v : Visit} {s : State}

/-- The return address of a call fits below the frame of the dispatcher. -/
theorem AtBlock.link (h : AtBlock (j.under 8) v off s) :
    UserSpan j.p.writable (v.a.sp - word 104 - 8) 8 := by
  have deep : j.need + 112 ≤ v.a.depth := h.given.area.1
  have held := h.given.frame.held
  have low := h.user.write (held.low (k := 112) (n := 8) held.write (by omega) (by omega))
  rwa [show v.a.sp - word 104 - 8 = v.a.sp - word 112 from BitVec.sub_sub _ _ _]

/-- The dispatcher does what the Script rule says for an opcode of the first
table if the function of the opcode does. -/
theorem dispatch_opcode (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (site : (op.toNat, off, n, fn) ∈ opcodeSites) (run : Handles j lib fn opcodeArgs op) :
    Handles (j.under 112) lib btcdAMD64DispatchOpcodeBase dispatchArgs op := by
  obtain ⟨at_, call, leave, low, back⟩ := opcode_blocks _ site
  rw [UInt8.ofNat_toNat] at at_
  dsimp only at at_ call leave low back
  refine dispatch_call known at_ back (fun v s same here image => ?_)
    (fun sp g s runs _ => ⟨by rw [runs.pc]; exact back, s, .refl, _, 0, leave, runs, rfl, rfl⟩) run
  subst same
  have code := (known _ _ here.given.extra).code
  obtain ⟨vm, rec, ptr, len, cap⟩ := here.args
  exact arrives_mono (opcode_run call image code.1 here.run here.link low)
    fun t ⟨enters, rax, rbx, rcx, rdi, rsi⟩ => ⟨enters, rax.trans rec, rbx.trans ptr,
      rcx.trans len, rdi.trans cap, rsi.trans vm⟩

/-- The block may read the first byte of the engine. -/
theorem AtBlock.engine (h : AtBlock (j.under 8) v off s) :
    UserSpan j.p.readable (s.regs 0) 1 := by
  have := h.given.holds.engine.read.field 0 1 (by decide)
  rw [BitVec.add_zero] at this
  rw [h.args.1]
  exact h.user.read this

/-- The same for the second table. The method only gets the main stack. -/
theorem dispatch_stack (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (site : (op.toNat, k, off, fn) ∈ stackSites) (run : Handles j lib fn (stackArgs k) op) :
    Handles (j.under 112) lib btcdAMD64DispatchOpcodeBase dispatchArgs op := by
  obtain ⟨at_, call, leave, low, small, back⟩ := stack_blocks _ site
  rw [UInt8.ofNat_toNat] at at_
  dsimp only at at_ call leave low small back
  refine dispatch_call known at_ back (fun v s same here image => ?_)
    (fun sp g s runs _ => ⟨by rw [runs.pc]; exact back, s, .refl, _, 0, leave, runs, rfl, rfl⟩) run
  subst same
  have code := (known _ _ here.given.extra).code
  exact arrives_mono (stack_run call image code.1 here.run here.link low here.engine small)
    fun t ⟨enters, rax, rbx⟩ => ⟨enters, rax.trans (congrArg (· + 288) here.args.1), rbx⟩

end BtcLean.Impl.ISA.X86.Loop
