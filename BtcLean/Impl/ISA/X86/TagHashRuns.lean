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
  {depth e fee cost most : Nat} {a table : Word}

/-- A slice of inputs keeps its bytes. -/
private theorem argument_steady {n : Nat} (span : Span (fun x => p.readable x ∧ I x) a n)
    (small : n < 2 ^ 64) (same : ∀ x, I x → J x ∧ heap x = m x) :
    ShaReply.argument heap a (word n) = ShaReply.argument m a (word n) := by
  unfold ShaReply.argument
  congr 1
  funext i
  have lt : i.val < n := i.isLt.trans_eq (Nat.mod_eq_of_lt small)
  exact congrArg (fun b => (⟨b⟩ : UInt8)) (same _ (span.2 _ lt).2).2

/-- The table of tag hashes depends only on the inputs. -/
theorem _root_.BtcLean.Impl.ISA.TagMap.steady (h : TagMap p I m table)
    (same : ∀ x, I x → J x ∧ heap x = m x) : TagMap p J heap table := by
  have group : readLE heap (table + 16) 8 = readLE m (table + 16) 8 :=
    read_steady (h.header.field 16 8 (by decide)) same
  refine ⟨span_steady h.header same, (read_steady (h.header.field 24 8 (by decide)) same).trans
    h.small, (read_steady (h.header.field 34 1 (by decide)) same).trans h.idle, ?_, fun j lt => ?_⟩
  · rw [group]
    exact span_steady h.group same
  rw [group]
  have part (off k : Nat) (fits : off + k ≤ 392) := h.group.field off k fits
  rcases h.entries j lt with free | ⟨key, few, len, span, bytes, value⟩
  · exact .inl (free.trans_eq (congrArg BitVec.toNat (same _ (h.group.2 j (by omega)).2).2.symm))
  have at_ : readLE heap (readLE m (table + 16) 8 + word (8 + 48 * j)) 8 =
      readLE m (readLE m (table + 16) 8 + word (8 + 48 * j)) 8 :=
    read_steady (part (8 + 48 * j) 8 (by omega)) same
  have len' := read_steady (part (8 + 48 * j + 8) 8 (by omega)) same
  refine .inr ⟨key, few, len'.trans len, ?_, ?_, ?_⟩
  · rw [at_]
    exact span_steady span same
  · rw [at_]
    exact (argument_steady span (by omega) same).trans bytes
  exact (argument_steady (part (8 + 48 * j + 16) 32 (by omega)) (by decide) same).trans value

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
