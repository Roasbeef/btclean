import BtcLean.Impl.ISA.X86.EvalCheckSigFrame

/-!
  # The incoming x86-64 EvalChecksig stack

  Four arguments follow the link, in the reverse of the push order.
  The pointer copied last is the checker. Its contents are not
  constrained by the interpretation of the caller's frame.

  Checked claims:
  * The link and all stack arguments have their observed caller values.
  * The Boolean output byte is initially one.
-/

namespace BtcLean.Impl.ISA.X86.Eval.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base bias sp fs old stack script : Word} {s t : State}

variable {array left right fn : Word}

/-- The stack arguments at the actual EvalChecksig entry refer back
to the original handler fields before any of the argument writes. -/
theorem arguments (m : Memory) (sp array : Word) :
    let heap := atCall m sp array
    readLE heap (sp - 40) 8 = coreAMD64EvalScriptBase + 13704 ∧
    readLE heap (sp - 32) 8 = readLE m (sp + 72#64) 8 ∧
    readLE heap (sp - 24) 8 = versionWord m sp ∧
    readLE heap (sp - 16) 8 = readLE m (sp + 152#64) 8 ∧
    readLE heap (sp - 8) 8 = sp + 178 ∧
    readLE heap (sp + 178) 1 = 1 := by
  simp only [atCall, called, BitVec.sub_eq_add_neg]
  refine ⟨Scan.read_eight .., ?_, ?_, ?_, ?_, ?_⟩
  · rw [DisjointRead.read_field _ sp (-40) (-32) _ 8 8 (by decide), Scan.read_eight]
    exact preparedRead m sp array _ _ (by decide) (by decide)
  · rw [DisjointRead.read_field _ sp (-40) (-24) _ 8 8 (by decide),
      DisjointRead.read_field _ sp (-32) (-24) _ 8 8 (by decide), Scan.read_eight, versionWord,
      preparedRead m sp array _ _ (by decide) (by decide)]
    rfl
  · rw [DisjointRead.read_field _ sp (-40) (-16) _ 8 8 (by decide),
      DisjointRead.read_field _ sp (-32) (-16) _ 8 8 (by decide),
      DisjointRead.read_field _ sp (-24) (-16) _ 8 8 (by decide), Scan.read_eight]
    exact preparedRead m sp array _ _ (by decide) (by decide)
  · rw [DisjointRead.read_field _ sp (-40) (-8) _ 8 8 (by decide),
      DisjointRead.read_field _ sp (-32) (-8) _ 8 8 (by decide),
      DisjointRead.read_field _ sp (-24) (-8) _ 8 8 (by decide),
      DisjointRead.read_field _ sp (-16) (-8) _ 8 8 (by decide)]
    rw [prepared, BitVec.sub_eq_add_neg, Scan.read_eight]
  rw [DisjointRead.read_field _ sp (-40) 178 _ 8 1 (by decide),
      DisjointRead.read_field _ sp (-32) 178 _ 8 1 (by decide),
      DisjointRead.read_field _ sp (-24) 178 _ 8 1 (by decide),
      DisjointRead.read_field _ sp (-16) 178 _ 8 1 (by decide), prepared, BitVec.sub_eq_add_neg,
      DisjointRead.read_field _ sp (-8) 178 _ 8 1 (by decide)]
  simp [readLE, storeLE]

end BtcLean.Impl.ISA.X86.Eval.CheckSig
