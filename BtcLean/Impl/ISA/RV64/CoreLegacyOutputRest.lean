import BtcLean.Impl.ISA.Core.VectorCount
import BtcLean.Impl.ISA.RV64.CoreCounts
import BtcLean.Impl.ISA.RV64.CoreLegacyInput
import BtcLean.Impl.ISA.X86.StackReads

/-!
  # The record `Rest`

  The registers that are live after the inputs.

  Checked claims:
  * NONE has the base type two.
  * SINGLE has the base type three.
  * These registers are callee-saved.
-/

namespace BtcLean.Impl.ISA.RV64.CoreLegacy

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (isNone isSingle)
open CoreSha (Service saved)
open Eval.WitnessHash
open CoreSpend (Room)
open X86 (Counts.value Counts.signed Counts.add Counts.same)

set_option maxRecDepth 65536

variable {p : Permissions} {sp tx gp tp row : Word} {m : Memory}
  {r a b : Nat → Word} {i j n : Nat} {method : UInt8}

/-- NONE has the base type two. -/
theorem none_test (method : UInt8) :
    (fullWord method &&& 31#64 == 2#64) = isNone method.toUInt32 := by
  have all : ∀ i : Fin 256, (fullWord ⟨⟨i⟩⟩ &&& 31#64 == 2#64) =
      isNone (⟨⟨i⟩⟩ : UInt8).toUInt32 := by decide +kernel
  exact all method.toBitVec.toFin

/-- SINGLE has the base type three. -/
theorem single_test (method : UInt8) :
    (fullWord method &&& 31#64 == 3#64) = isSingle method.toUInt32 := by
  have all : ∀ i : Fin 256, (fullWord ⟨⟨i⟩⟩ &&& 31#64 == 3#64) =
      isSingle (⟨⟨i⟩⟩ : UInt8).toUInt32 := by decide +kernel
  exact all method.toBitVec.toFin

/-- The registers that are live after the inputs. -/
structure Rest (sp tx gp tp : Word) (i : Nat) (g : Nat → Word) : Prop where
  /-- The stack pointer. -/
  top : g 2 = sp
  /-- The global pointer. -/
  gp : g 3 = gp
  /-- The thread pointer. -/
  tp : g 4 = tp
  /-- The hash context. -/
  hash : g 20 = sp + mainAt
  /-- The transaction. -/
  tx : g 21 = tx
  /-- The signed position. -/
  signed : g 27 = word i

/-- These registers are callee-saved. -/
theorem Rest.same (h : Rest sp tx gp tp i a) (same : ∀ q ∈ [2, 3, 4, 20, 21, 27], b q = a q) :
    Rest sp tx gp tp i b :=
  ⟨(same 2 (by simp)).trans h.top, (same 3 (by simp)).trans h.gp, (same 4 (by simp)).trans h.tp,
    (same 20 (by simp)).trans h.hash, (same 21 (by simp)).trans h.tx,
    (same 27 (by simp)).trans h.signed⟩

end BtcLean.Impl.ISA.RV64.CoreLegacy
