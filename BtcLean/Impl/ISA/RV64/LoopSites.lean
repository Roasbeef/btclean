import BtcLean.Impl.ISA.RV64.LoopBlock
import BtcLean.Impl.ISA.RV64.LoopLeaf

/-!
  # Every opcode function that btcd's RV64 dispatcher calls

  42 opcodes have a function that takes the opcode record, the pushed bytes and
  the engine. 11 opcodes call a method of the main stack with a number. The two
  tables list the blocks and the functions. The kernel checks them against the
  linked image.

  Checked claims:
  * If the function of an opcode in one of the tables does what the Script rule
    says, then the dispatcher does so for this opcode.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)

set_option maxRecDepth 100000

/-- The opcodes with a function of their own: the opcode, the offset of its
block and the address of its function. -/
def opcodeSites : List (Nat × Nat × Word) :=
  [(99, 512, 0x2cb440), (100, 538, 0x2cb520), (107, 946, 0x2cbbd8), (108, 972, 0x2cbcd0),
    (115, 1198, 0x2cbdc8), (121, 1412, 0x2cbf38), (122, 1438, 0x2cc0c8), (130, 1570, 0x2cc148),
    (135, 1642, 0x2cc200), (136, 1616, 0x2cc348), (139, 1776, 0x2cc398), (140, 1810, 0x2cc3f8),
    (143, 1852, 0x2cc458), (144, 1878, 0x2cc4b8), (145, 1972, 0x2cc520), (146, 1920, 0x2cc590),
    (147, 1946, 0x2cc5f8), (148, 2086, 0x2cc680), (154, 2180, 0x2cc708), (155, 2128, 0x2cc7a0),
    (156, 2154, 0x2cc838), (157, 2222, 0x2cc8c8), (158, 2248, 0x2cc918), (159, 2342, 0x2cc9a8),
    (160, 2290, 0x2cca38), (161, 2316, 0x2ccac8), (162, 2400, 0x2ccb58), (163, 2426, 0x2ccbe8),
    (164, 2520, 0x2ccc78), (165, 2468, 0x2ccd08), (166, 2494, 0x2ccdb0), (167, 2562, 0x2ccf58),
    (168, 2588, 0x2cd260), (169, 2694, 0x2cd460), (170, 2668, 0x2cd608), (172, 2744, 0x2cd808),
    (173, 2770, 0x2ce230), (174, 2838, 0x2ce660), (175, 2812, 0x2cf128), (177, 2880, 0x2cb6a8),
    (178, 2906, 0x2cb918), (186, 3198, 0x2ce280)]

/-- The opcodes that call a method of the main stack: the opcode, the number,
the offset of the block and the address of the method. -/
def stackSites : List (Nat × Nat × Nat × Word) :=
  [(109, 2, 1062, 0x2d5c38), (110, 2, 1014, 0x2d5cd8), (111, 3, 1038, 0x2d5cd8),
    (112, 2, 1118, 0x2d6118), (113, 2, 1142, 0x2d5e88), (114, 2, 1174, 0x2d5fd0),
    (117, 1, 1272, 0x2d5c38), (118, 1, 1364, 0x2d5cd8), (120, 1, 1340, 0x2d6118),
    (123, 1, 1526, 0x2d5e88), (124, 1, 1480, 0x2d5fd0)]

private theorem opcode_blocks : ∀ e ∈ opcodeSites, leaf (UInt8.ofNat e.1) = e.2.1 ∧
    Has e.2.1 16 (opcodeBlock e.2.1 e.2.2) ∧ Resumes (e.2.1 + 16) ∧
    quiet (landing (UInt8.ofNat e.1)).2 = true := by decide +kernel

private theorem stack_blocks : ∀ e ∈ stackSites, leaf (UInt8.ofNat e.1) = e.2.2.1 ∧
    Has e.2.2.1 14 (stackBlock e.2.2.1 e.2.1 e.2.2.2) ∧ Resumes (e.2.2.1 + 14) ∧
    quiet (landing (UInt8.ofNat e.1)).2 = true := by decide +kernel


variable {j : Job} {lib : Library} {op : UInt8} {off n : Nat} {fn : Word}

/-- The block of an opcode of the first table calls its function and returns after it. -/
theorem opcode_site (site : (op.toNat, off, fn) ∈ opcodeSites) :
    CallBlock j op off (off + 16) fn opcodeArgs ∧ Resumes (off + 16) := by
  obtain ⟨at_, call, leave, still⟩ := opcode_blocks _ site
  rw [UInt8.ofNat_toNat] at at_ still
  dsimp only at at_ call leave
  refine ⟨⟨at_, leave.1, fun data r m image ex engine ⟨q, args, regs⟩ => ?_⟩, leave⟩
  have same {k : Nat} (far : 8 < k) : r k = q k := by
    rw [regs k (by omega), settled, lookup_quiet still (.inr far), Option.getD_none]
  obtain ⟨t, path, pc, link, sp, g, t10, t11, t12, t13, t14, mem⟩ := opcode_run call image ex
  obtain ⟨vm, rec, ptr, len, cap⟩ := args
  exact ⟨t, path, pc, link, sp, g, ⟨t10.trans ((same (by decide)).trans rec),
    t11.trans ((same (by decide)).trans ptr), t12.trans ((same (by decide)).trans len),
    t13.trans ((same (by decide)).trans cap), t14.trans ((same (by decide)).trans vm)⟩, mem⟩

/-- The same for the second table. The method only gets the main stack. -/
theorem stack_site (site : (op.toNat, n, off, fn) ∈ stackSites) :
    CallBlock j op off (off + 14) fn (stackArgs n) ∧ Resumes (off + 14) := by
  obtain ⟨at_, call, leave, still⟩ := stack_blocks _ site
  rw [UInt8.ofNat_toNat] at at_ still
  dsimp only at at_ call leave
  refine ⟨⟨at_, leave.1, fun data r m image ex engine ⟨q, args, regs⟩ => ?_⟩, leave⟩
  have same {k : Nat} (far : 8 < k) : r k = q k := by
    rw [regs k (by omega), settled, lookup_quiet still (.inr far), Option.getD_none]
  have self : r 10 = j.pl.vm := (same (by decide)).trans args.1
  obtain ⟨t, path, pc, link, sp, g, t10, t11, mem⟩ := stack_run (r := r) call image ex
    (by rw [self]; simpa using engine.2 0 (by decide))
  exact ⟨t, path, pc, link, sp, g, ⟨t10.trans (by rw [self]), t11⟩, mem⟩

/-- The dispatcher does what the Script rule says for an opcode of the first
table if the function of the opcode does. -/
theorem dispatch_opcode (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (site : (op.toNat, off, fn) ∈ opcodeSites) (run : Runs j lib fn opcodeArgs op) :
    Runs (j.under 104) lib btcdRV64DispatchOpcodeBase dispatchArgs op :=
  dispatch_call (err := (· 10)) known (opcode_site site).1
    (fun _ _ image ex read => leave_run (opcode_site (j := j) site).2.2 image ex read) run

/-- The same for the second table. -/
theorem dispatch_stack (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (site : (op.toNat, n, off, fn) ∈ stackSites) (run : Runs j lib fn (stackArgs n) op) :
    Runs (j.under 104) lib btcdRV64DispatchOpcodeBase dispatchArgs op :=
  dispatch_call (err := (· 10)) known (stack_site site).1
    (fun _ _ image ex read => leave_run (stack_site (j := j) site).2.2 image ex read) run

end BtcLean.Impl.ISA.RV64.Loop
