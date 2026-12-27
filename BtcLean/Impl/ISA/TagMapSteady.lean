import BtcLean.Impl.ISA.SteadyInputs
import BtcLean.Impl.ISA.TagMap

/-!
  # The table of tag hashes in every later memory

  The table belongs to the inputs of every routine that looks up a tag, so no
  routine changes it.

  Checked claims:
  * The table is right in every memory with the same inputs.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {I J : Word → Prop} {m heap : Memory} {table : Word}

/-- The table of tag hashes depends only on the inputs. -/
theorem TagMap.steady (h : TagMap p I m table)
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

end BtcLean.Impl.ISA
