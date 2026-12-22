import BtcLean.Impl.ISA.RV64.EngineWitnessSigningEncoder
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierLayout

/-!
  # The initialized RV64 serializer channel

  Checked claims:
  * The ordered layout installs the callable helpers and the pool handle.
  * Driver and encoder writes retain the channel and the second SHA routine.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

/-- The verifier mapping contains the linked channel images. -/
theorem poolPlacedIn {count : Nat} {pk : List UInt8}
    (all : Segment.Installed m (SplitFixture.parts i count sig pk verifierSegments)) :
    Segment.Installed m channelImages := by
  apply all.subset (by decide +kernel)
  intro seg mem
  have seen : seg ∈ verifierSegments := by
    rw [verifierSegments, List.mem_insertionSort]
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ mem))))))
  exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl seen)))


/-- The serializer methods and initialized channel are installed at their
actual addresses in the selected transaction. -/
theorem poolPlaced (valid : i < body.inputs.val.length)
    (fit : body.inputs.val.length ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) (input : TxIn)
    (fits : Segment.ordered 0xf000 (verifierSegments ++ [.field 0x1000000 0x4000]) = true) :
    Segment.Installed (verifierMemory body i input sig h) channelImages := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have bound := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have all : Segment.Installed (verifierMemory body i input sig h)
      (SplitFixture.parts i body.inputs.val.length sig (Script.payToPubKeyHashScript h)
        verifierSegments) :=
    .overlay (SplitFixture.ordered valid fit small bound fits)
  exact poolPlacedIn all

/-- The eleven file-backed segments and the initialized channel handle
remain distinct. The startup channel value is a runtime assumption. -/
structure PoolImages (m : Memory) : Prop where
  /-- The complete pool group is readable at the original addresses. -/
  symbol : ∀ {base : Word} {bytes : Array (BitVec 8)} (j : Nat),
    channelImages[j]? = some (.image base bytes) →
    Loaded live old m base bytes (Span permissions.readable base bytes.size)
  /-- The fixture models a channel initialized by the Go startup code. -/
  channel : readLE m btcdRV64BinarySerializer 8 = SerializerChannel.channel
  /-- The original SHA trampoline will route the second hash call. -/
  sha256Jump : Loaded live old m btcdRV64Sha256TrampolineBase btcdRV64Sha256Trampoline
    (TextAccess permissions btcdRV64Sha256TrampolineBase btcdRV64Sha256Trampoline.size)
  /-- The same one-shot SHA function used by HASH160 remains executable. -/
  sha256 : Loaded live old m btcdRV64Sha256Base btcdRV64Sha256
    (TextAccess permissions btcdRV64Sha256Base btcdRV64Sha256.size)

/-- The pool's installed segments supply the nonzero channel handle
and eleven images. The original layout supplies both SHA ranges. -/
theorem PoolImages.initial (ok : Segment.Installed m channelImages)
    {count : Nat} {pk : List UInt8}
    (source : Segment.Installed m (DigestLayout.parts i count sig pk)) : PoolImages m := by
  refine ⟨?_, ok.readField (i := 11) rfl,
    DigestLayout.codeIn source 19 rfl (by decide +kernel),
    DigestLayout.codeIn source 15 rfl (by decide +kernel)⟩
  intro a data j idx
  have all : channelImages.all (fun s => decide (0x10000 ≤ s.start.toNat ∧
      s.start.toNat + s.size ≤ 0x1000000)) = true := by decide +kernel
  have fit : 0x10000 ≤ a.toNat ∧ a.toNat + data.size ≤ 0x1000000 :=
    of_decide_eq_true (List.all_eq_true.mp all _ (List.mem_iff_getElem?.mpr ⟨j, idx⟩))
  have after : old.toNat + 296 ≤ a.toNat := le_trans (by decide) fit.1
  exact ⟨ok.mapped idx, readable (by omega), high (by omega) (by omega),
    separate (by decide) (by omega) (.inl after)⟩

/-- Preserving live memory protects the methods and initialized handle. -/
theorem PoolImages.after (images : PoolImages m)
    (keep : Core.Heap.Preserved live old 296 m heap) : PoolImages heap :=
  ⟨fun j idx => (images.symbol j idx).after keep, (keep _ _ (high (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))).trans images.channel,
    images.sha256Jump.after keep, images.sha256.after keep⟩

/-- The verifier mapping supplies all channel images at the encoder call. -/
theorem EncoderAt.imagesOfLayout {source : Memory}
    (enc : EncoderAt tx i h signature.data method (u.regs 10) x f g)
    (writer : SigningWriter tx i h signature.data method w b x)
    (site : LegacyHashAt source
      tx.body i h signature.data method j s u)
    (cut : SigningCut u v 116) (exit : StripReturned (u.regs 10) (keyHashCode h signature.data) v t)
    (entry : CloneAt tx.body i method (u.regs 10) (keyHashCode h signature.data) t c)
    (copied : CloneCopied tx.body i method (u.regs 10) (keyHashCode h signature.data) c y z)
    (ready : SigningReady tx.body i method (u.regs 10) (keyHashCode h signature.data).length z w)
    (layout : SigningLayout source tx.body i input sig h) :
    PoolImages g.mem := by
  have images := PoolImages.initial (poolPlacedIn layout.verifier)
    layout.digest
  have keep := (ready.kept entry copied exit cut).trans writer.held.kept
  exact images.after (site.kept.trans (keep.trans enc.state.frame.kept))

/-- The channel is read from the same selected entry that supplies
the working transaction, through the actual encoder invocation. -/
theorem EncoderAt.images (enc : EncoderAt tx i h signature.data method (u.regs 10) x f g)
    (writer : SigningWriter tx i h signature.data method w b x)
    (site : LegacyHashAt (verifierMemory tx.body i input sig h)
      tx.body i h signature.data method j s u)
    (cut : SigningCut u v 116) (exit : StripReturned (u.regs 10) (keyHashCode h signature.data) v t)
    (entry : CloneAt tx.body i method (u.regs 10) (keyHashCode h signature.data) t c)
    (copied : CloneCopied tx.body i method (u.regs 10) (keyHashCode h signature.data) c y z)
    (ready : SigningReady tx.body i method (u.regs 10) (keyHashCode h signature.data).length z w)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    PoolImages g.mem := by
  exact EncoderAt.imagesOfLayout enc writer site cut exit entry copied ready
    (.fixture site.tx unlock size input)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
