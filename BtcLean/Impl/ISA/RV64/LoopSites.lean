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
  [(99, 512, 0x2cd8c8), (100, 538, 0x2cd9a8), (107, 946, 0x2ce060), (108, 972, 0x2ce158),
    (115, 1198, 0x2ce250), (121, 1412, 0x2ce3c0), (122, 1438, 0x2ce550), (130, 1570, 0x2ce5d0),
    (135, 1642, 0x2ce688), (136, 1616, 0x2ce7d0), (139, 1776, 0x2ce820), (140, 1810, 0x2ce880),
    (143, 1852, 0x2ce8e0), (144, 1878, 0x2ce940), (145, 1972, 0x2ce9a8), (146, 1920, 0x2cea18),
    (147, 1946, 0x2cea80), (148, 2086, 0x2ceb08), (154, 2180, 0x2ceb90), (155, 2128, 0x2cec28),
    (156, 2154, 0x2cecc0), (157, 2222, 0x2ced50), (158, 2248, 0x2ceda0), (159, 2342, 0x2cee30),
    (160, 2290, 0x2ceec0), (161, 2316, 0x2cef50), (162, 2400, 0x2cefe0), (163, 2426, 0x2cf070),
    (164, 2520, 0x2cf100), (165, 2468, 0x2cf190), (166, 2494, 0x2cf238), (167, 2562, 0x2cf3e0),
    (168, 2588, 0x2cf6e8), (169, 2694, 0x2cf8e8), (170, 2668, 0x2cfa90), (172, 2744, 0x2cfc90),
    (173, 2770, 0x2d06b8), (174, 2838, 0x2d0ae8), (175, 2812, 0x2d15b0), (177, 2880, 0x2cdb30),
    (178, 2906, 0x2cdda0), (186, 3198, 0x2d0708)]

/-- The opcodes that call a method of the main stack: the opcode, the number,
the offset of the block and the address of the method. -/
def stackSites : List (Nat × Nat × Nat × Word) :=
  [(109, 2, 1062, 0x2d80d0), (110, 2, 1014, 0x2d8170), (111, 3, 1038, 0x2d8170),
    (112, 2, 1118, 0x2d85b0), (113, 2, 1142, 0x2d8320), (114, 2, 1174, 0x2d8468),
    (117, 1, 1272, 0x2d80d0), (118, 1, 1364, 0x2d8170), (120, 1, 1340, 0x2d85b0),
    (123, 1, 1526, 0x2d8320), (124, 1, 1480, 0x2d8468)]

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
