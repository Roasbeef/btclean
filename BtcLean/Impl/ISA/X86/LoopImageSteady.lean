import BtcLean.Impl.ISA.Spend.BodyAligned
import BtcLean.Impl.ISA.X86.LoopImage

/-!
  # The linked image depends only on the inputs

  The loop carries the facts about the code and the constants from one opcode to
  the next. No opcode changes an input.

  Checked claims:
  * The image is still loaded in every memory with the same inputs, and more
    inputs do no harm.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)

variable {p : Permissions} {I J : Word → Prop} {m heap : Memory}

/-- Linked code depends only on the inputs. -/
theorem Linked.steady {t : Word × Array (BitVec 8)} (h : Linked p I m t)
    (same : ∀ x, I x → J x ∧ heap x = m x) : Linked p J heap t :=
  ⟨h.1, h.2.1.mono fun x one => (same x one).1, fun i lt =>
    (same _ (h.2.1.2 i lt)).2.trans (h.2.2 i lt)⟩

/-- A linked constant depends only on the inputs. -/
theorem _root_.BtcLean.Impl.ISA.Constant.steady {t : Word × Array (BitVec 8)}
    (h : Constant p I m t) (same : ∀ x, I x → J x ∧ heap x = m x) : Constant p J heap t :=
  ⟨h.1, h.2.1.mono fun x one => (same x one).1, fun i lt =>
    (same _ (h.2.1.2 i lt)).2.trans (h.2.2 i lt)⟩

/-- A word of inputs keeps its value. -/
theorem read_steady {b : Word} {n : Nat} (span : Span (fun x => p.readable x ∧ I x) b n)
    (same : ∀ x, I x → J x ∧ heap x = m x) : readLE heap b n = readLE m b n :=
  Spend.TxRead.Spans.keep (fun x (one : p.readable x ∧ I x) => (same x one.2).2) span

/-- Readable inputs stay readable inputs. -/
theorem span_steady {b : Word} {n : Nat} (span : Span (fun x => p.readable x ∧ I x) b n)
    (same : ∀ x, I x → J x ∧ heap x = m x) : Span (fun x => p.readable x ∧ J x) b n :=
  span.mono fun x one => ⟨one.1, (same x one.2).1⟩

/-- The opcode tables depend only on the inputs. -/
theorem Opcodes.steady (h : Opcodes p I m) (same : ∀ x, I x → J x ∧ heap x = m x) :
    Opcodes p J heap where
  slot := span_steady h.slot same
  records := span_steady h.records same
  hits := span_steady h.hits same
  barrier := span_steady h.barrier same
  off := (read_steady h.barrier same).trans h.off
  live := by
    refine ⟨(read_steady h.slot same).trans h.live.1, fun op => ?_⟩
    obtain ⟨name, width, hit⟩ := h.live.2 op
    have bound := op.toNat_lt
    have row : Span (fun x => p.readable x ∧ I x) (record btcdAMD64OpcodesBase op) 32 := by
      rw [Loop.record_place]
      exact h.records.field _ _ (by omega)
    refine ⟨?_, (read_steady (row.field 24 8 (by decide)) same).trans width, ?_⟩
    · have first := (same _ (row.2 0 (by decide)).2).2
      rw [show record btcdAMD64OpcodesBase op + BitVec.ofNat 64 0 =
        record btcdAMD64OpcodesBase op from BitVec.add_zero _] at first
      exact first.trans name
    · have eq : op.toBitVec.zeroExtend 64 = BitVec.ofNat 64 op.toNat := by
        apply BitVec.eq_of_toNat_eq
        simp
      rw [eq] at hit ⊢
      exact (same _ (h.hits.2 _ bound).2).2.trans hit

/-- The image of OP_CHECKSIG depends only on the inputs. -/
theorem OpCheckSig.Image.steady (h : OpCheckSig.Image p I m)
    (same : ∀ x, I x → J x ∧ heap x = m x) : OpCheckSig.Image p J heap where
  user := h.user
  code t mem := (h.code t mem).steady same
  driver t mem := (h.driver t mem).steady same
  writers t mem := (h.writers t mem).steady same
  lenders t mem := (h.lenders t mem).steady same
  tags t mem := (h.tags t mem).steady same
  data t mem := (h.data t mem).steady same
  types t mem := (h.types t mem).steady same
  orders t mem := (h.orders t mem).steady same
  opcodes := h.opcodes.steady same
  cell := span_steady h.cell same

/-- The image of both signature opcodes depends only on the inputs. -/
theorem Multisig.Image.steady (h : Multisig.Image p I m)
    (same : ∀ x, I x → J x ∧ heap x = m x) : Multisig.Image p J heap where
  toImage := h.toImage.steady same
  opcode t mem := (h.opcode t mem).steady same
  descriptors t mem := (h.descriptors t mem).steady same

/-- The image of the loop depends only on the inputs. -/
theorem Loop.LoopImage.steady (h : LoopImage p I m) (same : ∀ x, I x → J x ∧ heap x = m x) :
    LoopImage p J heap where
  signing := h.signing.steady same
  codes t mem := (h.codes t mem).steady same
  tables t mem := (h.tables t mem).steady same
  names op := by
    have at8 := read_steady ((h.row op).field 8 8 (by decide)) same
    have at16 := read_steady ((h.row op).field 16 8 (by decide)) same
    change Tokenizer.InData _ (readLE heap (record btcdAMD64OpcodesBase op + BitVec.ofNat 64 8) 8)
      (readLE heap (record btcdAMD64OpcodesBase op + BitVec.ofNat 64 16) 8) ∧
      4 ≤ (readLE heap (record btcdAMD64OpcodesBase op + BitVec.ofNat 64 16) 8).toNat ∧
      (readLE heap (record btcdAMD64OpcodesBase op + BitVec.ofNat 64 16) 8).toNat ≤ 22
    rw [at8, at16]
    exact h.names op
  data := h.data

end BtcLean.Impl.ISA.X86
