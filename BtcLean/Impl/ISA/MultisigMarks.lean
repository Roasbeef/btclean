import BtcLean.Impl.ISA.MultisigTables

/-!
  # The marks in a signature record of btcd's opcodeCheckMultiSig

  After the first parse of a signature the opcode writes the result to byte 24
  of its record and the number one to byte 25. The next passes read the two
  bytes and do not parse the signature again.

  Checked claims:
  * The two stores change only these two bytes.
  * The tables with their marks hold what the encoding check and the parser
    said about the signature.
-/

namespace BtcLean.Impl.ISA.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {low high rest top : Nat} {p : Permissions} {H : GoHeap} {I : Word → Prop}
  {sp keys sigs rec bit : Word} {depth i : Nat} {c : Call} {flags : Script.Flags}
  {m : Memory} {recs : List Word} {x : Item}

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
theorem Tables.mark (t : Tables low high rest top p H I sp depth c flags keys sigs recs m)
    (at_ : recs[i]? = some rec) (sig : c.sigs.reverse[i]? = some x)
    (fine : Spend.derFault flags x.bytes = none)
    (value : bit &&& 0xff = if Spend.signatureParses x.bytes.dropLast then 1 else 0)
    (spent : GoSpent H sp [(rec, 32)] 0 m (marked m rec bit)) :
    Tables low high rest top p H I sp depth c flags keys sigs recs (marked m rec bit) := by
  have mem := List.mem_of_getElem? at_
  have clear := t.clear rec mem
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
        exact ⟨⟨(keep 0 (by decide)).trans old.slice.1, (keep 8 (by decide)).trans old.slice.2.1,
          (keep 16 (by decide)).trans old.slice.2.2⟩,
          .inr ⟨marked_second, fine, marked_first.trans value⟩⟩
      have away := other same one
      exact (t.held j a y one sigAt).same fun off n fits =>
        spent.read ((t.blocks a (List.mem_of_getElem? one)).own.safe.field off n fits)
          (.single (away.field off n fits)) }

end BtcLean.Impl.ISA.Multisig
