import BtcLean.Impl.ISA.X86.EngineWitnessStripSpace

/-!
  # The measured x86-64 separator filter input

  Checked claims:
  * The filter reads either the four-byte deletion buffer or the
    unmodified 25-byte script, with the original slice capacity.
  * The same selected constructor supplies live tables and the barrier.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

variable {dest z1 z2 z3 : State} {bytes : List UInt8}

variable {f v1 v2 : State} {idx cut : Nat} {output : List UInt8} {changed : Bool}

variable {len : Nat}

variable {link src : Word}

/-- The installed digest layout supplies the tokenizer and script bytes at the signing cut. -/
theorem SigningCut.sourceOfLayout {source : Memory} (cut : SigningCut u v 107)
    (entry : LegacyHashAt source body i h signature.data method j t u)
    (layout : SigningLayout source body i input sig h) (size : h.length = 20)
    (call : StripCall u v k) :
    StripView (u.regs 0) (keyHashCode h signature.data) k.mem := by
  have installed := layout.digest
  have ctx := DigestLayout.parserIn installed
  have keep := (entry.kept.trans cut.kept).trans call.frame.kept
  have setup := (DigestLayout.setupIn installed).after keep
  have shape := keyHashCode_length (sig := signature.data) size
  have bound : 0 < (keyHashCode h signature.data).length ∧
      (keyHashCode h signature.data).length ≤ 25 := by
    rw [shape]
    split <;> decide
  obtain ⟨access, safe, _⟩ := entry.space size
  refine ⟨call.images.strip, ctx.next.after keep, bound, access,
    ⟨safe, separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩,
    call.program entry cut size, ?_, setup.disabled, call.guard⟩
  · exact ctx.afterTables (bytes := []) (data := 0x9000)
      ⟨separate (by decide) (by decide) (by decide), separate (by decide) (by decide) (by decide),
        separate (by decide) (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩
      keep

/-- The selected script pointer denotes the entire independent script
code at the ordinary signing branch, with its tables and guard intact. -/
theorem SigningCut.source (cut : SigningCut u v 107)
    (entry : LegacyHashAt (verifierMemory body i input sig h) body i h signature.data method j t u)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (call : StripCall u v k) :
    StripView (u.regs 0) (keyHashCode h signature.data) k.mem := by
  exact SigningCut.sourceOfLayout cut entry (.fixture entry.tx unlock size input) size call

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
