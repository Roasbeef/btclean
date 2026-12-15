import BtcLean.Impl.ISA.X86.VerifyUnlockSigAppend

/-!
  # The second insertion preserves the builder's frame

  Both byte insertions have the same callee saves. Changing the
  script position from byte zero to byte one cannot affect those
  words. The saved return slot is the link to +363.

  Checked claims:
  * The restored guard, link and original five slots agree.
  * The only other writes are to the direct script and scratch.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

private theorem frameOne (m : Memory) :
    Scan.Framed m (placed m pushObject (builderSP + 5) 1) pushObject 32 := by
  unfold placed
  iterate 2 apply Scan.Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The same five register saves and guard survive the stores
at position one, just as at position zero. -/
theorem secondField_saved (x : State) :
    readLE (secondField x) (insertSP + 8) 8 = readLE x.mem (x.fsBase + 40) 8 ∧
      readLE (secondField x) (insertSP + 16) 8 = x.regs 3 ∧
      readLE (secondField x) (insertSP + 24) 8 = x.regs 5 ∧
      readLE (secondField x) (insertSP + 32) 8 = x.regs 12 ∧
      readLE (secondField x) (insertSP + 40) 8 = x.regs 13 ∧
      readLE (secondField x) (insertSP + 48) 8 = x.regs 14 := by
  have slots : Scan.Framed (inserted x) (secondField x) pushObject 32 := by
    intro a n gap
    exact (frameOne _ _ _ gap).trans (placedFrame _ _ _ _ gap).symm
  unfold Scan.Framed at slots
  simpa (disch := exact separate (by decide) (by decide) (by decide)) only [slots] using
    inserted_saved x

/-- The measured second call writes only in the 80 bytes below
the builder's canary and the output script. -/
theorem SecondSite.frame (site : SecondSite n array out x) (st : AtShift insertSP 1 x stub) :
    HeaderReads out.mem (secondField x) := by
  intro a k stack script
  have link : DisjointRead (builderSP - 8) 8 a k := stack.storeField 64 8 (by decide)
  have arg : DisjointRead (builderSP + 5) 1 a k := stack.storeField 77 1 (by decide)
  have gap : DisjointRead (insertSP - 8) 64 a k :=
    fun i hi => le_trans (by decide) (stack i hi)
  rw [secondField, ← st.mem, frameOne _ _ _ script, AtShift.frame st _ _ gap, site.mem,
    Eval.Signature.secondSaved, link.read_store, arg.read_store]

/-- The helper can reload its thread guard and the actual continuation
from the restored stack. -/
theorem SecondSite.links (site : SecondSite n array out x) (st : AtShift insertSP 1 x stub) :
    readLE (secondField x) (insertSP + 8) 8 = readLE (secondField x) (0x6000 + 40) 8 ∧
      readLE (secondField x) (insertSP + 56) 8 = coreAMD64BuildSignatureScriptBase + 363 := by
  have kept (a : Word) (below : DisjointRead (insertSP - 8) 64 a 8)
      (above : DisjointRead pushObject 32 a 8) :
      readLE (secondField x) a 8 = readLE x.mem a 8 := by
    rw [secondField, ← st.mem, frameOne _ _ _ above, AtShift.frame st _ _ below]
  constructor
  · rw [(secondField_saved x).1, site.tls,
      kept _ (separate (by decide) (by decide) (by decide))
        (separate (by decide) (by decide) (by decide))]
  rw [kept _ (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)), site.mem, Eval.Signature.secondSaved]
  exact Scan.read_eight _ _ _

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
