import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.ShaReply
import BtcLean.Impl.ISA.Spend.BodyAligned

/-!
  # Facts that depend only on the inputs of a routine

  A routine never changes its inputs. Facts about linked constants and about
  slices of inputs stay valid in every memory with the same inputs.

  Checked claims:
  * A constant, a word and a slice of inputs keep their values, and more
    inputs do no harm.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {I J : Word → Prop} {m heap : Memory} {a : Word} {n : Nat}

/-- A linked constant depends only on the inputs. -/
theorem Constant.steady {t : Word × Array (BitVec 8)} (h : Constant p I m t)
    (same : ∀ x, I x → J x ∧ heap x = m x) : Constant p J heap t :=
  ⟨h.1, h.2.1.mono fun x one => (same x one).1, fun i lt =>
    (same _ (h.2.1.2 i lt)).2.trans (h.2.2 i lt)⟩

/-- A word of inputs keeps its value. -/
theorem read_steady (span : Span (fun x => p.readable x ∧ I x) a n)
    (same : ∀ x, I x → J x ∧ heap x = m x) : readLE heap a n = readLE m a n :=
  Spend.TxRead.Spans.keep (fun x (one : p.readable x ∧ I x) => (same x one.2).2) span

/-- Readable inputs stay readable inputs. -/
theorem span_steady (span : Span (fun x => p.readable x ∧ I x) a n)
    (same : ∀ x, I x → J x ∧ heap x = m x) : Span (fun x => p.readable x ∧ J x) a n :=
  span.mono fun x one => ⟨one.1, (same x one.2).1⟩

/-- A slice of inputs keeps its bytes. -/
theorem argument_steady (span : Span (fun x => p.readable x ∧ I x) a n) (small : n < 2 ^ 64)
    (same : ∀ x, I x → J x ∧ heap x = m x) :
    ShaReply.argument heap a (word n) = ShaReply.argument m a (word n) := by
  unfold ShaReply.argument
  congr 1
  funext i
  have lt : i.val < n := i.isLt.trans_eq (Nat.mod_eq_of_lt small)
  exact congrArg (fun b => (⟨b⟩ : UInt8)) (same _ (span.2 _ lt).2).2

end BtcLean.Impl.ISA
