import BtcLean.Impl.ISA.RV64.CoreSecp.Code
import BtcLean.Impl.ISA.RV64.Tape.Generate
import BtcLean.Impl.ISA.Secp.Multiply

/-!
  # Field multiplication in Core on RV64

  Checked claims:
  * The linked functions multiply and square modulo the prime of the field.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSecp

open BtcLean.Impl.ISA.RV64.Tape BtcLean.Impl.ISA.Tape BtcLean.Impl.ISA.Secp

/-- The function `secp256k1_fe_mul_inner`. -/
def feMulInner : Function where
  entry := 0x6a47d2
  number := 0
  objects := [{ reg := 11, words := 5, read := true, written := false },
    { reg := 12, words := 5, read := true, written := false },
    { reg := 10, words := 5, read := false, written := true }]
  scalars := []
  sp := 2
  frame := 12
  result := none
  kept := saved
  code := feMulInnerCode
  pools := [⟨0, 0x9b9b38, [.const 0x1000003d10]⟩,
    ⟨0, 0x9b9b40, [.const 0x1000003d10000]⟩]
  callees := []
  joins := []

read_function feMulInner 2000

/-- The same function, with the result in the place of the first factor. -/
def feMulInnerSame : Function := { feMulInner with
  objects := [{ reg := 11, words := 5, read := true, written := true },
    { reg := 12, words := 5, read := true, written := false }]
  same := [(10, 11)] }

read_function feMulInnerSame 2000

theorem feMulInnerSame_extract : feMulInnerSame.extract = feMulInner.extract :=
  Extract.eq_of (by decide +kernel)

/-- The function `secp256k1_fe_sqr_inner`. -/
def feSqrInner : Function where
  entry := 0x6a4b28
  number := 1
  objects := [{ reg := 11, words := 5, read := true, written := false },
    { reg := 10, words := 5, read := false, written := true }]
  scalars := []
  sp := 2
  frame := 8
  result := none
  kept := saved
  code := feSqrInnerCode
  pools := [⟨0, 0x9b9b38, [.const 0x1000003d10]⟩,
    ⟨0, 0x9b9b40, [.const 0x1000003d10000]⟩]
  callees := []
  joins := []

read_function feSqrInner 2000

/-- The same function, with the result in the place of the argument. -/
def feSqrInnerSame : Function := { feSqrInner with
  objects := [{ reg := 11, words := 5, read := true, written := true }]
  same := [(10, 11)] }

read_function feSqrInnerSame 2000

theorem feSqrInnerSame_extract : feSqrInnerSame.extract = feSqrInner.extract :=
  Extract.eq_of (by decide +kernel)

/-- The function multiplies two field elements. -/
theorem feMulInner_multiplies (F : Calls) : Multiplies (feMulInner.extract.eval F) :=
  Multiplies.of_check (last := 230) (by decide +kernel)

/-- The function squares a field element. -/
theorem feSqrInner_squares (F : Calls) : Squares (feSqrInner.extract.eval F) :=
  Squares.of_check (last := 169) (by decide +kernel)

end BtcLean.Impl.ISA.RV64.CoreSecp
