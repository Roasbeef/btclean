import BtcLean.Impl.ISA.LoopList
import BtcLean.Impl.ISA.LoopScript
import BtcLean.Impl.ISA.RV64.CheckGiven
import BtcLean.Impl.ISA.RV64.LoopImage

/-!
  # The inputs of btcd's script loop on RV64

  The loop reads the linked image, the transaction, the fixed words of the
  engine and the list of scripts. No function of the loop writes them. This
  module states their values as one condition.

  Checked claims:
  * The facts depend only on the inputs, and more inputs do no harm.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Script (SpendContext)

/-- The inputs `I` have the right values in the memory `m`. The engine at `pl.vm`
checks the input `index` of the transaction, and it runs the `scripts`. The byte
`mark` says whether the output script is a P2SH script. -/
structure LoopGiven (p : Permissions) (S V E : Service) (spend : SpendContext) (index : Nat)
    (pl : Place) (scripts : Scripts) (mark : Word) (I : Word → Prop) (m : Memory) : Prop where
  /-- The linked image. -/
  image : LoopImage p I m
  /-- The transaction, and the image for the signature opcodes. -/
  checks : CheckGiven p S V E spend pl.vm index I m
  /-- The version of the engine is zero. -/
  version : Span I (pl.vm + 80) 2 ∧ readLE m (pl.vm + 80) 2 = 0
  /-- The mark of a P2SH script. -/
  marked : Span I (pl.vm + 82) 1 ∧ readLE m (pl.vm + 82) 1 = mark
  /-- The scripts of the list. -/
  entry : ∀ i < pl.count, ScriptAt p I m pl.table i (scripts i).2.1 (scripts i).2.2 (scripts i).1

variable {p : Permissions} {S V E : Service} {spend : SpendContext} {index : Nat} {pl : Place}
  {scripts : Scripts} {mark : Word} {I J : Word → Prop} {m heap : Memory}

/-- The facts depend only on the inputs, and more inputs do no harm. -/
theorem LoopGiven.steady (h : LoopGiven p S V E spend index pl scripts mark I m)
    (same : ∀ x, I x → J x ∧ heap x = m x) :
    LoopGiven p S V E spend index pl scripts mark J heap := by
  have word {b v : Word} {n : Nat} (s : Span I b n ∧ readLE m b n = v) :
      Span J b n ∧ readLE heap b n = v :=
    ⟨s.1.mono fun x mem => (same x mem).1,
      (read_kept (keep := I) (fun x mem => (same x mem).2) s.1).trans s.2⟩
  exact ⟨h.image.steady same, h.checks.steady same, word h.version, word h.marked,
    fun i lt => (h.entry i lt).kept same⟩

end BtcLean.Impl.ISA.RV64.Loop
