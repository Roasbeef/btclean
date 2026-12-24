import BtcLean.Impl.ISA.X86.VerifyZeroKeyBranch
import BtcLean.Impl.ISA.X86.VerifyNullAdvance

/-!
  # The two source items during an empty-key backup

  Only the signature can own bytes. The caller, both headers and
  the signature remain readable while the saved array is written.

  Checked claims:
  * The source items lie outside the saved region.
  * A nonempty signature keeps its read permission.
  * The active stack survives writes to verifier spills and the saved region.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.TokenizerImages
open StackItems (withItems withRegion Contents Backed restrictFresh emptyTop)
open Eval.Payload.Initial (zeroKeyItems)
open GetOp (UserPermit)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}
  {flags : Script.Flags} {signature sig pk hash : List UInt8} {token : Script.Token}
  {address : Word} {m out heap : Memory} {empty : Bool}

/-- The caller, active vector, signature and private counter
lie outside the reserved region. -/
theorem zeroKeyBefore (h : ZeroKeyStack flags signature m t)
    {dst : Word} (later : vector.toNat ≤ dst.toNat) {x : Word}
    (active : withRegion (withItems live (zeroKeyItems signature))
        (Core.SequencePool.headers 2) 48 x ∨ (x - tag).toNat < 8) : occupied dst x := by
  change 0x4580000 ≤ dst.toNat at later
  rcases active with (old | vec) | privateWord
  · have cap := h.earlier x old
    change x.toNat < 0x4000000 + 1024 * 2 at cap
    exact .inl (by omega)
  · have b := Core.SequencePool.region (pointer := Core.SequencePool.headers 2) (n := 48)
      (by decide) vec
    change 0x4200040 ≤ x.toNat ∧ x.toNat < 0x4200040 + 48 at b
    exact .inl (by omega)
  have b := Core.SequencePool.region (pointer := tag) (n := 8) (by decide) privateWord
  exact .inr (le_trans (by decide : 0x4581000 ≤ tag.toNat) b.1)

/-- A nonempty signature is the lower item under its payload pointer. -/
theorem signatureMember (pos : 0 < signature.length) :
    (Core.SequencePool.payload 0, signature) ∈ zeroKeyItems signature := by
  simp [List.ne_nil_of_length_pos pos]

/-- The first iteration reads the signature payload with the
permission established by the first interpreter. -/
theorem zeroKeyPayload (h : ZeroKeyStack flags signature m t) (pos : 0 < signature.length) :
    UserSpan permissions.readable (Core.SequencePool.payload 0) signature.length ∧
    Span (occupied vector) (Core.SequencePool.payload 0) signature.length ∧
    DisjointRead (sp + 1864#64) 8 (Core.SequencePool.payload 0) signature.length := by
  have own := h.main.storage.2.1
  have mem := signatureMember pos
  have alloc := own.fresh mem pos
  exact ⟨alloc.1.2.1,
    (own.span mem).mono fun _ x => zeroKeyBefore h (by decide) (.inl (.inl x)),
    (alloc.apart (held (by decide))).flip⟩

/-- The active items survive writes outside the prior storage
or below the verifier's offset +1920. -/
theorem zeroKeyStack (h : ZeroKeyStack flags signature m t)
    (keep : Heap.Preserved (occupied vector) sp 1920 t.mem out) :
    ItemStack permissions live out sp (Core.SequencePool.headers 2) 2
      (zeroKeyItems signature) := by
  have header := h.main.header.after (out := out) fun i hi =>
    keep _ _ ((initial (held (by decide) : Span live (sp + 1984#64) 24)).field i 8 hi)
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead sp 1920 (sp + 1984#64) 24).field i 8 hi)
  obtain ⟨contents, own, alloc⟩ := h.main.storage
  have stack : Span live sp 1920 := held (by decide)
  have array : Span (occupied vector) (Core.SequencePool.headers 2) 48 :=
    (StackItems.regionSpan (withItems live (zeroKeyItems signature))
      (addr := Core.SequencePool.headers 2) (n := 48) (by decide)).mono fun _ x =>
        zeroKeyBefore h (by decide) (.inl x)
  refine ⟨h.main.nonempty, h.main.fits, header, contents.after (StackItems.headersOfReads ?_)
    (own.protectedReads ?_), own, alloc⟩
  · intro i k fit
    exact keep _ _ (array.field i k fit) ((h.main.apart stack).field i k fit)
  intro a k region away
  exact keep _ _ (region.mono fun _ x => zeroKeyBefore h (by decide) (.inl (.inl x)))
    (away _ _ stack)

/-- An empty signature has a null header in the first active slot. -/
theorem emptySignature (h : ItemStack permissions live m sp (Core.SequencePool.headers 2) 2
    (zeroKeyItems [])) : Output.Header m (source false) 0 0 0 :=
  h.storage.1.head.1

/-- The second active slot always has a null header. -/
theorem emptyKey (h : ItemStack permissions live m sp (Core.SequencePool.headers 2) 2
    (zeroKeyItems signature)) : Output.Header m (source true) 0 0 0 :=
  h.storage.1.tail.head.1

/-- The first active slot names the signature payload when it has bytes. -/
theorem heldSignature (h : ItemStack permissions live m sp (Core.SequencePool.headers 2) 2
    (zeroKeyItems signature)) (pos : 0 < signature.length) :
    Output.Holds m (source false) (Core.SequencePool.payload 0)
      (Core.SequencePool.payload 0 + word signature.length) signature := by
  have item := h.storage.1.head
  rwa [ite_eq_right (List.ne_nil_of_length_pos pos)] at item

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
