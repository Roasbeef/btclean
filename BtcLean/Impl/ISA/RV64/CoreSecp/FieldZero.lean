import BtcLean.Impl.ISA.RV64.CoreSecp.Code
import BtcLean.Impl.ISA.RV64.Tape.Generate
import BtcLean.Impl.ISA.Secp.Normal
import BtcLean.Impl.ISA.Tape.Cone
import Std.Tactic.BVDecide

/-!
  # Comparison of field elements with zero in Core on RV64

  Checked claims:
  * The linked functions decide if an element is zero modulo the prime of the field.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSecp

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Tape BtcLean.Impl.ISA.Tape BtcLean.Impl.ISA.Secp

/-- The function `secp256k1_fe_impl_normalizes_to_zero`. -/
def feImplNormalizesToZero : Function where
  entry := 0x6a4f8a
  number := 5
  objects := [{ reg := 10, words := 5, read := true, written := false }]
  scalars := []
  sp := 2
  frame := 0
  result := some 10
  kept := saved
  code := feImplNormalizesToZeroCode
  pools := []
  callees := []
  joins := []

read_function feImplNormalizesToZero 2000

/-- The function `secp256k1_fe_impl_normalizes_to_zero_var`. -/
def feImplNormalizesToZeroVar : Function where
  entry := 0x6a5006
  number := 6
  objects := [{ reg := 10, words := 5, read := true, written := false }]
  scalars := []
  sp := 2
  frame := 0
  result := some 10
  kept := saved
  code := feImplNormalizesToZeroVarCode
  pools := [⟨0, 0x9b9b50, [.const 0xffffefffffc2f]⟩]
  callees := []
  joins := [(6967334, 0), (6967346, 0)]

read_function feImplNormalizesToZeroVar 2000

/-- The low 52 bits of a word. -/
private def low (i : Nat) : Operation := .binary .and (.node i) (.const 0xfffffffffffff)

/-- The function decides if an element is zero. -/
theorem feImplNormalizesToZero_testsZero (F : Calls) :
    TestsZero (feImplNormalizesToZero.extract.eval F) := by
  refine TestsZero.of_extend (more := [low 18, low 13, low 10]) (by decide +kernel)
    (TestsZero.of_check (last := 37) (x := .node 34) (near := [.node 11, .node 35, .node 36,
      .node 37, .node 24]) (by decide +kernel) (by decide +kernel) fun args w trace bound => ?_)
  simp only [List.map_cons, List.map_nil, Operand.of] at bound ⊢
  have bound := Within.five bound (by decide)
  tape_cone trace [24] [11, 35, 36, 37, 34]
  simp only [wide, BtcLean.Secp256k1.fieldPrime, Nat.reducePow, Nat.reduceSub, Nat.reduceAdd]
    at bound ⊢
  bv_decide

/-- The function decides if an element is zero. -/
theorem feImplNormalizesToZeroVar_testsZero (F : Calls) :
    TestsZero (feImplNormalizesToZeroVar.extract.eval F) := by
  refine TestsZero.of_extend (more := [low 16, low 14, low 12]) (by decide +kernel)
    (TestsZero.of_check (last := 76) (x := .node 69) (near := [.node 9, .node 74, .node 75,
      .node 76, .node 20]) (by decide +kernel) (by decide +kernel) fun args w trace bound => ?_)
  simp only [List.map_cons, List.map_nil, Operand.of] at bound ⊢
  have bound := Within.five bound (by decide)
  tape_cone trace [] [9, 74, 75, 76, 20, 69]
  simp only [wide, BtcLean.Secp256k1.fieldPrime, Nat.reducePow, Nat.reduceSub, Nat.reduceAdd]
    at bound ⊢
  bv_decide

end BtcLean.Impl.ISA.RV64.CoreSecp
