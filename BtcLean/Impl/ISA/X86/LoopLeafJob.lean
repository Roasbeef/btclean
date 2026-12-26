import BtcLean.Impl.ISA.LoopTapBase
import BtcLean.Impl.ISA.LoopWitnessJob
import BtcLean.Impl.ISA.RV64.LoopTapped

/-!
  # The loop for a tapscript on x86-64

  btcd runs a tapscript with the same loop as every other script. Its rules depend on the
  annex and the leaf hash, which the Taproot data holds.

  Checked claims:
  * What the opcodes of the tapscript need depends only on the inputs.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Memory Word)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Script (SpendContext tapleafHash)
open BtcLean.Script.Taproot (annex?)

/-- What the memory holds while a tapscript runs: the premises of all opcodes, and the inputs
of the signatures with the Taproot data at `obj`. -/
def leafExtra (j : Job) (obj : Word) (spend : SpendContext) (witness : List (List UInt8))
    (script : List UInt8) (most : Nat) (I : Word → Prop) (m : Memory) : Prop :=
  j.extra I m ∧ Span I j.pl.vm 128 ∧
    TapSigns j.p I m j.pl.vm obj spend (annex? witness) (tapleafHash 0xc0 script) most

/-- These facts depend only on the inputs. -/
theorem leafExtra_steady (j : Job) (obj : Word) (spend : SpendContext)
    (witness : List (List UInt8)) (script : List UInt8) (most : Nat) (I J : Word → Prop)
    (m heap : Memory) (h : leafExtra j obj spend witness script most I m)
    (same : ∀ x, I x → J x ∧ heap x = m x) : leafExtra j obj spend witness script most J heap :=
  ⟨j.steady _ _ _ _ h.1 same, h.2.1.mono fun x mem => (same x mem).1, h.2.2.steady h.2.1 same⟩

/-- The loop for a tapscript with the Taproot data at `obj`. The script is at `text`, and it is
the last one of the list at `new`. -/
def leafJob (j : Job) (obj : Word) (spend : SpendContext) (witness : List (List UInt8))
    (most : Nat) (new text : Word) (size : Nat) (script : List UInt8) : Job :=
  (j.tapped obj).last .tapscript (spend.signatureChecker (annex? witness)
    (some (tapleafHash 0xc0 script))) (leafExtra j obj spend witness script most)
    (leafExtra_steady j obj spend witness script most) new text size script

end BtcLean.Impl.ISA.X86.Loop
