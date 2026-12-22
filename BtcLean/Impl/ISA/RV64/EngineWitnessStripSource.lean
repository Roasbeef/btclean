import BtcLean.Impl.ISA.RV64.EngineWitnessStripView

/-!
  # Both P2PKH script sources remain intact at the separator pass

  Checked claims:
  * The filter reads either the four-byte deletion buffer or the
    unmodified 25-byte script, with the original slice capacity.
  * The same selected constructor supplies live tables and the barrier.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i pos : Nat} {sig h bytes code : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8} {m heap : Memory}
  {j s t u v a b c : State} {ptr : Word}

private theorem argument {len : Word} (actual : ShaReply.argument m ptr len = code) :
    ∀ i (hi : i < code.length), m (ptr + word i) = code[i].toBitVec := by
  subst code
  intro i hi
  simp [ShaReply.argument]

/-- The installed digest layout supplies the tokenizer and script bytes at the signing cut. -/
theorem SigningCut.sourceOfLayout {source : Memory} (cut : SigningCut u v 116)
    (entry : LegacyHashAt source body i h signature.data method j t u)
    (layout : SigningLayout source body i input sig h) (size : h.length = 20) :
    StripView (v.regs 10) (keyHashCode h signature.data) v.mem := by
  have installed := layout.digest
  have ctx := DigestLayout.imageIn installed
  have keep := entry.kept.trans cut.kept
  have setup := (DigestLayout.setupIn installed).1.after keep
  have shape := keyHashCode_length (sig := signature.data) size
  have bound : 0 < (keyHashCode h signature.data).length ∧
      (keyHashCode h signature.data).length ≤ 25 := by
    rw [shape]
    split <;> decide
  rw [cut.script.1]
  have clear (sp : Word) (n : Nat) (lo : 0x7000 ≤ sp.toNat)
      (hi : sp.toNat + n ≤ 0x9000) :
      DisjointRead sp n (u.regs 10) (keyHashCode h signature.data).length := by
    rw [entry.extent.1, shape]
    split <;> exact separate (hi.trans (by decide)) (by decide)
      (.inl (hi.trans (by decide)))
  refine ⟨entry.helpers.strip.after cut.kept, ctx.next.after keep, bound, ?_,
    ⟨clear _ _ (by decide) (by decide), separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩,
    ?_, ?_, setup.disabled, ?_⟩
  · rw [entry.extent.1, shape]
    split <;> exact readable (by decide)
  · intro k hk
    rw [cut.mem, signingSaved_frame.byte (clear _ _ (by decide) (by decide)) hk]
    exact argument entry.program k hk
  · exact ctx.afterTables (bytes := []) (data := 0x9000)
      ⟨separate (by decide) (by decide) (by decide), separate (by decide) (by decide) (by decide),
        separate (by decide) (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩
      keep
  exact (cut.kept _ _ ctx.guard ctx.apart).trans entry.guard

/-- The selected script pointer denotes the entire independent script
code at the ordinary signing branch, with its tables and guard intact. -/
theorem SigningCut.source (cut : SigningCut u v 116)
    (entry : LegacyHashAt (verifierMemory body i input sig h) body i h signature.data method j t u)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    StripView (v.regs 10) (keyHashCode h signature.data) v.mem := by
  exact SigningCut.sourceOfLayout cut entry (.fixture entry.tx unlock size input) size

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
