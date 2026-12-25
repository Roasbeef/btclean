import BtcLean.Impl.ISA.RV64.MultisigWalked

/-!
  # The marks in the signature records of btcd's RV64 opcodeCheckMultiSig

  After the parser of the signature returned, the walk writes its answer to
  byte 24 of the record and sets byte 25.

  Checked claims:
  * The two stores keep the memory facts of the walk.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call Item)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {sp keys sigs src rec bit : Word}
  {depth cap cost i : Nat} {c : Call} {flags : Script.Flags} {code : List UInt8}
  {start m : Memory} {l : List (Nat × Word)} {recs : List Word} {x : Item}

/-- The memory after the two stores. -/
def marked (m : Memory) (rec bit : Word) : Memory :=
  storeLE 1 (storeLE 1 m (rec + 24) bit) (rec + 25) 1

/-- The stores change the record only. -/
theorem marked_changes : Changes [(rec, 32)] m (marked m rec bit) :=
  (Changes.store (off := 24) (width := 1) (.head _) (by decide) (by simp) _ _).trans
    (Changes.store (off := 25) (width := 1) (.head _) (by decide) (by simp) _ _)

/-- The stores change two bytes. -/
theorem marked_flags : Changes [(rec + word 24, 2)] m (marked m rec bit) :=
  (Changes.store (off := 0) (width := 1) (.head _) (by decide) (by simp [word]) _ _).trans
    (Changes.store (off := 1) (width := 1) (.head _) (by decide)
      (by rw [word, BitVec.add_assoc]; rfl) _ _)

/-- The first mark. -/
theorem marked_first : readLE (marked m rec bit) (rec + 24) 1 = bit &&& 0xff := by
  have ne : ¬(rec + 24 - (rec + 25)).toNat < 1 := by
    rw [show rec + 24 - (rec + 25) = (-1 : Word) by bv_decide]
    decide
  simp only [marked, readLE, storeLE, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at ne ⊢
  rw [ite_eq_right ne, ite_eq_left (by rw [BitVec.sub_self]; decide), BitVec.sub_self]
  bv_decide

/-- The second mark. -/
theorem marked_second : readLE (marked m rec bit) (rec + 25) 1 = 1 := by
  simp only [marked, readLE, storeLE]
  simp

/-- The marks of a signature that the walk has just parsed. -/
theorem Walked.mark
    (h : Walked p H I sp depth c flags start keys sigs recs src cap code cost l m)
    (above : Above l = true) (at_ : recs[i]? = some rec) (sig : c.sigs.reverse[i]? = some x)
    (fine : Spend.derFault flags x.bytes = none)
    (value : bit = if Spend.signatureParses x.bytes.dropLast then 1 else 0) :
    Walked p H I sp depth c flags start keys sigs recs src cap code cost l (marked m rec bit) := by
  have mem := List.mem_of_getElem? at_
  have t := h.tables
  obtain ⟨paused, spent⟩ := h.paused.stored (heap := marked m rec bit) (t.blocks rec mem)
    marked_changes above
  have clear := t.clear rec mem
  refine ⟨paused, ?_, h.coded.keep spent (.single (h.coded.clear rec mem))⟩
  have other {j : Nat} {a : Word} (ne : j ≠ i) (one : recs[j]? = some a) :
      DisjointRead rec 32 a 32 := by
    obtain ⟨lj, ej⟩ := List.getElem?_eq_some_iff.mp one
    obtain ⟨li, ei⟩ := List.getElem?_eq_some_iff.mp at_
    subst ej ei
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · exact (List.pairwise_iff_getElem.mp t.fresh j i lj li lt).flip
    exact List.pairwise_iff_getElem.mp t.fresh i j li lj gt
  exact {
    keyBlock := t.keyBlock.spent spent
    sigBlock := t.sigBlock.spent spent
    apart := t.apart
    rows := t.rows.spent spent t.keyBlock.own.safe le_rfl (.single clear.1)
    blocks := fun a one => (t.blocks a one).spent spent
    clear := t.clear
    away := t.away
    fresh := t.fresh
    cells := fun j a one =>
      (spent.read (t.sigBlock.own.safe.field _ 8 (t.cell one))
        (.single (clear.2.field _ 8 (t.cell one)))).trans (t.cells j a one)
    few := t.few
    held := fun j a y one sigAt => by
      by_cases same : j = i
      · subst same
        obtain rfl := Option.some.inj (at_.symm.trans one)
        obtain rfl := Option.some.inj (sig.symm.trans sigAt)
        have old := t.held j rec x at_ sig
        have keep (off : Nat) (fits : off + 8 ≤ 24) :
            readLE (marked m rec bit) (rec + BitVec.ofNat 64 off) 8 =
              readLE m (rec + BitVec.ofNat 64 off) 8 :=
          marked_flags.read (.single (Segwit.gap_disjoint (by omega) (by omega) (by omega)))
        refine ⟨⟨(keep 0 (by decide)).trans old.slice.1, (keep 8 (by decide)).trans old.slice.2.1,
          (keep 16 (by decide)).trans old.slice.2.2⟩, .inr ⟨marked_second, fine, ?_⟩⟩
        rw [marked_first, value]
        split <;> rfl
      have away := other same one
      exact (t.held j a y one sigAt).same fun off n fits =>
        spent.read ((t.blocks a (List.mem_of_getElem? one)).own.safe.field off n fits)
          (.single (away.field off n fits)) }

end BtcLean.Impl.ISA.RV64.Multisig
