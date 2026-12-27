import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.RV64.MethodCopy
import BtcLean.Impl.ISA.Spend.BodyAligned

/-!
  # Linked code for a caller with more inputs on RV64

  A routine passes the facts about its code, its constants and the write barrier
  to a callee. The callee may count more bytes among its inputs.

  Checked claims:
  * The facts stay valid as long as the old inputs keep their values.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)

variable {p : Permissions} {I K : Word → Prop} {first m : Memory} {t : Word × Array (BitVec 8)}

/-- Linked code stays linked. -/
theorem RV64.Linked.more (h : RV64.Linked p K first t) (sub : ∀ x, K x → I x)
    (same : ∀ x, K x → m x = first x) : RV64.Linked p I m t :=
  ⟨h.1, h.2.1.mono sub, fun i hi => (same _ (h.2.1.2 i hi)).trans (h.2.2 i hi)⟩

/-- A constant stays loaded. -/
theorem Constant.more (h : Constant p K first t) (sub : ∀ x, K x → I x)
    (same : ∀ x, K x → m x = first x) : Constant p I m t :=
  ⟨h.1, h.2.1.mono sub, fun i hi => (same _ (h.2.1.2 i hi)).trans (h.2.2 i hi)⟩

/-- The write barrier stays off. -/
theorem RV64.Method.Quiet.more (h : RV64.Method.Quiet p K first) (sub : ∀ x, K x → I x)
    (same : ∀ x, K x → m x = first x) : RV64.Method.Quiet p I m :=
  ⟨h.1.mono fun x mem => ⟨mem.1, sub x mem.2⟩,
    (Spend.TxRead.Spans.keep (fun x (one : p.readable x ∧ K x) => same x one.2) h.1).trans h.2⟩

end BtcLean.Impl.ISA
