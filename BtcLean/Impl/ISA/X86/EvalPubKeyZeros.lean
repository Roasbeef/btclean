import BtcLean.Impl.ISA.Core.SecpParse
import BtcLean.Impl.ISA.X86.EvalPubKeyDer

/-!
  # The 64-byte compact initialization block on x86-64

  Each aligned XMM0 store writes two consecutive zero words. The
  eight word writes supply precisely the buffer required by the
  restricted compact parser contract.

  Checked claims:
  * The stores change no read outside the first 64 local bytes.
  * The entire buffer reads back as the independent zero request.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data obj pub vec digest : Word} {s t u : State} {n : Nat}

/-- Four consecutive vector stores clear eight words. -/
def cleared (m : Memory) (sp : Word) : Memory :=
  let a := storeLE 8 m sp 0
  let b := storeLE 8 a (sp + 8) 0
  let c := storeLE 8 b (sp + 16) 0
  let d := storeLE 8 c (sp + 24) 0
  let e := storeLE 8 d (sp + 32) 0
  let f := storeLE 8 e (sp + 40) 0
  let g := storeLE 8 f (sp + 48) 0
  storeLE 8 g (sp + 56) 0

/-- Only reads intersecting the compact input can change. -/
theorem cleared_frame (m : Memory) (sp : Word) :
    Scan.Framed m (cleared m sp) sp 64 := by
  unfold cleared
  iterate 7 apply Scan.Framed.write (by decide)
  intro a n gap
  have safe : DisjointRead sp 8 a n := fun j hj => (by decide : 8 ≤ 64).trans (gap j hj)
  exact safe.read_store _ _

/-- The initialized input contains exactly the 64 required zero bytes. -/
theorem cleared_bytes (m : Memory) (sp : Word) :
    ∀ j, ∀ hj : j < SecpParse.zero.length,
      cleared m sp (sp + word j) = SecpParse.zero[j].toBitVec := by
  intro j hj
  simp only [SecpParse.zero, List.length_replicate] at hj
  simp only [cleared, storeLE, ← BitVec.sub_sub, BitVec.add_comm sp (word j),
    BitVec.add_sub_cancel]
  interval_cases j <;> rfl

end BtcLean.Impl.ISA.X86.Eval.PubKey
