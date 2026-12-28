import BtcLean.Impl.ISA.RV64.CoreSecp.Code
import BtcLean.Impl.ISA.RV64.Tape.Generate
import BtcLean.Impl.ISA.Secp.Bytes
import BtcLean.Impl.ISA.Tape.Cone
import Std.Tactic.BVDecide

/-!
  # Numbers and bytes in Core on RV64

  Checked claims:
  * The linked functions read field elements and scalars from 32 bytes, and write them.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSecp

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Tape BtcLean.Impl.ISA.Tape BtcLean.Impl.ISA.Secp

/-- The function `secp256k1_fe_impl_set_b32_mod`. -/
def feImplSetB32Mod : Function where
  entry := 0x6a509e
  number := 7
  objects := [{ reg := 11, words := 4, align := 1, read := true, written := false },
    { reg := 10, words := 5, read := false, written := true }]
  scalars := []
  sp := 2
  frame := 0
  result := none
  kept := saved
  code := feImplSetB32ModCode
  pools := []
  callees := []
  joins := []

read_function feImplSetB32Mod 2000

/-- The function `secp256k1_fe_impl_get_b32`. -/
def feImplGetB32 : Function where
  entry := 0x6a51ce
  number := 8
  objects := [{ reg := 11, words := 5, read := true, written := false },
    { reg := 10, words := 4, align := 1, read := false, written := true }]
  scalars := []
  sp := 2
  frame := 0
  result := none
  kept := saved
  code := feImplGetB32Code
  pools := []
  callees := []
  joins := []

read_function feImplGetB32 2000

/-- The function `secp256k1_scalar_set_b32`. -/
def scalarSetB32 : Function where
  entry := 0x6aa5a4
  number := 16
  objects := [{ reg := 11, words := 4, align := 1, read := true, written := false },
    { reg := 10, words := 4, read := false, written := true }]
  scalars := []
  same := [(12, 0)]
  sp := 2
  frame := 0
  result := none
  kept := saved
  code := scalarSetB32Code
  pools := [⟨0, 0x9b9b70, [.const 0xbfd25e8cd0364140]⟩,
    ⟨0, 0x9b9b78, [.const 0xbaaedce6af48a03a]⟩,
    ⟨0, 0x9b9cd0, [.const 0xbaaedce6af48a03b]⟩,
    ⟨0, 0x9b9cf0, [.const 0x402da1732fc9bebf]⟩,
    ⟨0, 0x9b9d00, [.const 0x4551231950b75fc4]⟩]
  callees := []
  joins := []

read_function scalarSetB32 2000

/-- The function `secp256k1_scalar_set_b32`. -/
def scalarSetB32Flag : Function where
  entry := 0x6aa5a4
  number := 116
  objects := [{ reg := 11, words := 4, align := 1, read := true, written := false },
    { reg := 10, words := 4, read := false, written := true },
    { reg := 12, words := 0, tail := 4, align := 4, read := false, written := true }]
  scalars := []
  sp := 2
  frame := 0
  result := none
  kept := saved
  code := scalarSetB32Code
  pools := [⟨0, 0x9b9b70, [.const 0xbfd25e8cd0364140]⟩,
    ⟨0, 0x9b9b78, [.const 0xbaaedce6af48a03a]⟩,
    ⟨0, 0x9b9cd0, [.const 0xbaaedce6af48a03b]⟩,
    ⟨0, 0x9b9cf0, [.const 0x402da1732fc9bebf]⟩,
    ⟨0, 0x9b9d00, [.const 0x4551231950b75fc4]⟩]
  callees := []
  joins := []

read_function scalarSetB32Flag 2000

/-- The function `secp256k1_scalar_get_b32`. -/
def scalarGetB32 : Function where
  entry := 0x6aa3b8
  number := 17
  objects := [{ reg := 11, words := 4, read := true, written := false },
    { reg := 10, words := 4, align := 1, read := false, written := true }]
  scalars := []
  sp := 2
  frame := 0
  result := none
  kept := saved
  code := scalarGetB32Code
  pools := []
  callees := []
  joins := []

read_function scalarGetB32 2000

private theorem outs_setB32Mod : feImplSetB32Mod.extract.outs =
    [.node 30, .node 56, .node 82, .node 108, .node 129] := by decide +kernel

/-- The function reads an element from 32 bytes. -/
theorem feImplSetB32Mod_reads (F : Calls) : ReadsElement (feImplSetB32Mod.extract.eval F) := by
  refine ReadsElement.of_check (last := 129) (by decide +kernel) (by decide +kernel)
    fun args w trace => ?_
  rw [outs_setB32Mod]
  simp only [List.map_cons, List.map_nil, Operand.of]
  suffices _ ∧ _ from this.imp_right Within.of_five
  tape_cone trace [0, 1, 2, 3] [30, 56, 82, 108, 129]
  simp only [wide, swap, Nat.reducePow, Nat.reduceSub]
  bv_decide

/-- The function writes the 32 bytes of an element. -/
theorem feImplGetB32_writes (F : Calls) : WritesElement (feImplGetB32.extract.eval F) := by
  refine WritesElement.of_check (last := 134) (x := .node 92) (y := .node 106) (z := .node 120)
    (t := .node 134) (by decide +kernel) (by decide +kernel) fun args w trace bound => ?_
  have bound := Within.five bound (by decide)
  simp only [Operand.of]
  tape_cone trace [0, 1, 2, 3, 4] [92, 106, 120, 134]
  simp only [wide, swap, Nat.reducePow, Nat.reduceSub] at bound ⊢
  bv_decide

/-- The function writes the 32 bytes of a scalar. -/
theorem scalarGetB32_writes (F : Calls) : WritesScalar (scalarGetB32.extract.eval F) := by
  refine WritesScalar.of_check (last := 119) (x := .node 77) (y := .node 91) (z := .node 105)
    (t := .node 119) (by decide +kernel) (by decide +kernel) fun args w trace => ?_
  simp only [Operand.of]
  tape_cone trace [0, 1, 2, 3] [77, 91, 105, 119]
  simp only [wide, swap]
  bv_decide

/-- The function reads a number from 32 bytes and reduces it. -/
theorem scalarSetB32_reads (F : Calls) : ReadsScalar (scalarSetB32.extract.eval F) := by
  refine ReadsScalar.of_check (last := 154) (near := [.node 32, .node 61, .node 90, .node 119])
    (x := .node 139) (by decide +kernel) (by decide +kernel) (fun args w trace => ?_)
    fun args w facts small => ?_
  · simp only [List.map_cons, List.map_nil, Operand.of, List.cons.injEq, and_true]
    tape_cone trace [0, 1, 2, 3] [32, 61, 90, 119]
    simp only [swap]
    bv_decide
  · have trace := facts.trace
    simp only [List.map_cons, List.map_nil, Operand.of] at small ⊢
    tape_cone trace [32, 61, 90, 119] [139]
    simp only [wide, BtcLean.Secp256k1.groupOrder, Nat.reduceMul] at small ⊢
    bv_decide

/-- The function reads a number from 32 bytes and reduces it, and it tells if the number was too
large. -/
theorem scalarSetB32Flag_reads (F : Calls) :
    ReadsScalarFlag (scalarSetB32Flag.extract.eval F) := by
  refine ReadsScalarFlag.of_check (last := 155) (flag := .node 155) ?_ (by decide +kernel)
    (by decide +kernel) fun args w trace => ?_
  · refine ReadsScalar.of_check (last := 155) (near := [.node 32, .node 61, .node 90, .node 119])
      (x := .node 139) (by decide +kernel) (by decide +kernel) (fun args w trace => ?_)
      fun args w facts small => ?_
    · simp only [List.map_cons, List.map_nil, Operand.of, List.cons.injEq, and_true]
      tape_cone trace [0, 1, 2, 3] [32, 61, 90, 119]
      simp only [swap]
      bv_decide
    · have trace := facts.trace
      simp only [List.map_cons, List.map_nil, Operand.of] at small ⊢
      tape_cone trace [32, 61, 90, 119] [139]
      simp only [wide, BtcLean.Secp256k1.groupOrder, Nat.reduceMul] at small ⊢
      bv_decide
  · simp only [Operand.of]
    tape_cone trace [0, 1, 2, 3] [155]
    simp only [wide, swap, BtcLean.Secp256k1.groupOrder]
    bv_decide

end BtcLean.Impl.ISA.RV64.CoreSecp
