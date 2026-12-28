import BtcLean.Impl.ISA.RV64.CoreSecp.Code
import BtcLean.Impl.ISA.RV64.Tape.Generate
import BtcLean.Impl.ISA.Secp.Reduce
import BtcLean.Impl.ISA.Tape.Cone
import Std.Tactic.BVDecide

/-!
  # Scalar arithmetic in Core on RV64

  Checked claims:
  * The linked functions multiply, reduce, add and negate modulo the order of the group.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSecp

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Tape BtcLean.Impl.ISA.Tape BtcLean.Impl.ISA.Secp

/-- The function `secp256k1_scalar_mul_512`. -/
def scalarMul512 : Function where
  entry := 0x6a5680
  number := 12
  objects := [{ reg := 11, words := 4, read := true, written := false },
    { reg := 12, words := 4, read := true, written := false },
    { reg := 10, words := 8, read := false, written := true }]
  scalars := []
  sp := 2
  frame := 8
  result := none
  kept := saved
  code := scalarMul512Code
  pools := []
  callees := []
  joins := []

read_function scalarMul512 2000

/-- The function `secp256k1_scalar_reduce_512`. -/
def scalarReduce512 : Function where
  entry := 0x6a540a
  number := 13
  objects := [{ reg := 11, words := 8, read := true, written := false },
    { reg := 10, words := 4, read := false, written := true }]
  scalars := []
  sp := 2
  frame := 2
  result := none
  kept := saved
  code := scalarReduce512Code
  pools := [⟨0, 0x9b9b70, [.const 0xbfd25e8cd0364140]⟩,
    ⟨0, 0x9b9b78, [.const 0xbaaedce6af48a03a]⟩,
    ⟨0, 0x9b9cd0, [.const 0xbaaedce6af48a03b]⟩,
    ⟨0, 0x9b9cf0, [.const 0x402da1732fc9bebf]⟩,
    ⟨0, 0x9b9d00, [.const 0x4551231950b75fc4]⟩]
  callees := []
  joins := [(6968636, 6968648), (6968694, 6968706)]

read_function scalarReduce512 2000

/-- The function `secp256k1_scalar_add.isra.0`. -/
def scalarAdd : Function where
  entry := 0x6aa4b0
  number := 14
  objects := [{ reg := 11, words := 4, read := true, written := false },
    { reg := 12, words := 4, read := true, written := false },
    { reg := 10, words := 4, read := false, written := true }]
  scalars := []
  sp := 2
  frame := 0
  result := none
  kept := saved
  code := scalarAddCode
  pools := [⟨0, 0x9b9b70, [.const 0xbfd25e8cd0364140]⟩,
    ⟨0, 0x9b9b78, [.const 0xbaaedce6af48a03a]⟩,
    ⟨0, 0x9b9cd0, [.const 0xbaaedce6af48a03b]⟩,
    ⟨0, 0x9b9cf0, [.const 0x402da1732fc9bebf]⟩,
    ⟨0, 0x9b9d00, [.const 0x4551231950b75fc4]⟩]
  callees := []
  joins := []

read_function scalarAdd 2000

/-- The function `secp256k1_scalar_negate`. -/
def scalarNegate : Function where
  entry := 0x6a52de
  number := 15
  objects := [{ reg := 11, words := 4, read := true, written := false },
    { reg := 10, words := 4, read := false, written := true }]
  scalars := []
  sp := 2
  frame := 0
  result := none
  kept := saved
  code := scalarNegateCode
  pools := [⟨0, 0x9b9b58, [.const 0xbfd25e8cd0364141]⟩,
    ⟨0, 0x9b9cc0, [.const 0xbfd25e8cd0364142, .const 0x0, .const 0xbaaedce6af48a03b,
      .const 0x0, .const 0xfffffffffffffffe, .const 0x0]⟩]
  callees := []
  joins := []

read_function scalarNegate 2000

/-- The same function, with the result in the place of the argument. -/
def scalarNegateSame : Function := { scalarNegate with
  objects := [{ reg := 11, words := 4, read := true, written := true }]
  same := [(10, 11)] }

read_function scalarNegateSame 2000

theorem scalarNegateSame_extract : scalarNegateSame.extract = scalarNegate.extract :=
  Extract.eq_of (by decide +kernel)

/-- The function multiplies two numbers with 256 bits. -/
theorem scalarMul512_multiplies (F : Calls) : MultipliesWide (scalarMul512.extract.eval F) :=
  MultipliesWide.of_check (last := 143) (by decide +kernel)

/-- The function reduces a number with 512 bits. -/
theorem scalarReduce512_reduces (F : Calls) : ReducesWide (scalarReduce512.extract.eval F) := by
  refine ReducesWide.of_check (last := 172) (near := [.node 121, .node 129, .node 137, .node 140,
    .node 153]) (x := .node 157) (vs := whole 4 ++ [1]) (low := [.node 72, .node 87, .node 101,
    .node 109]) (k := .node 116) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
    fun args w facts small => ?_
  have trace := facts.trace
  have top : w 153 ≤ 1#64 := (Within.five facts.within (by decide)).2.2.2.2
  simp only [List.map_cons, List.map_nil, Operand.of] at small ⊢
  tape_cone trace [121, 129, 137, 140, 153] [157]
  simp only [wide, BtcLean.Secp256k1.groupOrder, Nat.reduceMul] at small ⊢
  bv_decide

/-- The function adds two scalars. -/
theorem scalarAdd_adds (F : Calls) : AddsScalars (scalarAdd.extract.eval F) := by
  refine AddsScalars.of_check (last := 60) (near := [.node 8, .node 11, .node 16, .node 21,
    .node 41]) (x := .node 45) (vs := whole 4 ++ [2]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) fun args w facts small => ?_
  have trace := facts.trace
  have top : w 41 ≤ 2#64 := (Within.five facts.within (by decide)).2.2.2.2
  simp only [List.map_cons, List.map_nil, Operand.of] at small ⊢
  tape_cone trace [8, 11, 16, 21, 41] [45]
  simp only [wide, BtcLean.Secp256k1.groupOrder, Nat.reduceMul] at small ⊢
  bv_decide

private theorem outs_negate : scalarNegate.extract.outs =
    [.node 27, .node 28, .node 29, .node 30] := by decide +kernel

/-- The function negates a scalar. -/
theorem scalarNegate_negates (F : Calls) : NegatesScalar (scalarNegate.extract.eval F) := by
  refine NegatesScalar.of_check (last := 30) (by decide +kernel) (by decide +kernel)
    fun args w trace small => ?_
  rw [outs_negate]
  simp only [List.map_cons, List.map_nil, Operand.of]
  tape_cone trace [0, 1, 2, 3] [27, 28, 29, 30]
  simp only [wide, BtcLean.Secp256k1.groupOrder] at small ⊢
  bv_decide

end BtcLean.Impl.ISA.RV64.CoreSecp
