import BtcLean.Impl.ISA.TagMapSteady
import BtcLean.Impl.ISA.X86.LoopImageSteady
import BtcLean.Impl.ISA.X86.TagHashRun

/-!
  # The linked TaggedHash for its callers on x86-64

  TaggedHash runs as machine code. Only the lookup of the tag, the SHA-256
  methods, the allocator and the byte move belong to the library.

  Checked claims:
  * The surroundings of TaggedHash depend only on the inputs.
  * The linked code gives the facts that the Taproot code needs.
-/

namespace BtcLean.Impl.ISA.X86.TagHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {I J : Word → Prop} {m heap : Memory}
  {depth e fee cost most : Nat}

/-- The surroundings depend only on the inputs. -/
theorem Needs.steady (h : Needs p lib H e fee I m) (same : ∀ x, I x → J x ∧ heap x = m x) :
    Needs p lib H e fee J heap :=
  { h with
    code := fun t mem => (h.code t mem).steady same
    hash := h.hash.steady same
    type := h.type.steady same
    cell := span_steady h.cell same
    tags := by
      rw [read_steady h.cell same]
      exact h.tags.steady same
    zero := span_steady h.zero same }

/-- The linked code gives the facts that its callers need. -/
theorem Needs.runs (h : Needs p lib H e fee I m) (deep : 304 + e ≤ depth) (floor : 392 ≤ depth)
    (price : fee + H.charge 32 ≤ cost) (few : most + 64 < 2 ^ 61) :
    TagRuns p lib H depth most cost I m := fun _ _ _ _ _ sub same enter args short room =>
  (hash_run (h.steady fun x mem => ⟨sub x mem, same x mem⟩) enter deep floor args (by omega)
    (price.trans room)).mono fun _ ⟨back, new, out, effect⟩ =>
      ⟨back, new, out, effect.weaken price⟩

end BtcLean.Impl.ISA.X86.TagHash
