import BtcLean.Impl.ISA.RV64.Decode.Inputs
import BtcLean.Impl.ISA.RV64.Decode.Outputs
import BtcLean.Impl.ISA.RV64.Decode.Scripts
import BtcLean.Impl.ISA.RV64.Decode.TxParts
import BtcLean.Impl.ISA.RV64.Decode.Witnesses

/-!
  # The transaction behind the number of inputs

  Checked claims:

  * `InputsRead.same`: stores to other places keep the inputs.
  * `leads_txBody`: from the number of inputs to the return.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BlockRules
open BtcLean.Serialize
open Wide Go

variable {G : Program} {S : Given} {r pool : Nat → Word} {start m₀ m heap : Memory}
  {ws old W : List (Word × Nat)} {f pc A P : Word} {cost spare k : Nat}
  {out : (Nat → Word) → Memory → Prop} {s t : Arena} {bs : List UInt8} {u ps : Nat → Word}
  {ins : List TxIn}

/-- An input without its witness only depends on its own bytes and on its script. -/
private theorem fields_framed : Framed 96 InputFields fun x : TxIn => x.scriptSig.code.val := by
  intro a p x m heap h one two
  have low : Same (a, 96) m heap := one
  have front : Part (a, 64) (a, 96) := by region
  have back : Part (a + 88#64, 8) (a, 96) := by region
  exact h.same (fun y hit => low y (front y hit)) (fun y hit => low y (back y hit)) two

/-- Stores to other places keep the inputs. -/
theorem InputsRead.same (h : InputsRead G r A P ins ps m s)
    (one : Same (A, 96 * ins.length) m heap) (two : Same (P, 8 * ins.length) m heap)
    (kept : ∀ q ∈ s.kept, Same q m heap) (sub : Inside s.kept t.kept)
    (msg : Same (r 10 + 8#64, 24) m heap) : InputsRead G r A P ins ps heap t where
  rows := h.rows
  cells := h.cells
  few := h.few
  read := RowsRead.same h.read fields_framed one two kept sub
  shown := h.shown
  ptr := (msg.read (by region)).trans h.ptr
  len := (msg.read (by region)).trans h.len
  cap := (msg.read (by region)).trans h.cap

/-- From the number of inputs to the return. -/
theorem leads_txBody (site : TxSite G S pool r start ws old) {c : UInt64} {b : Word} {v : UInt32}
    (st : TxState G S r ⟨r 2, ws, cost, m₀⟩ f 64 (spare + 2 * G.fee) k [(f, 1)] m s bs)
    (none : s.used = 0) (reserve : 8 * G.fee ≤ spare) (count : u 5 = c.toBitVec)
    (shown : Shown G.p.readable 1 (f, 1)) (value : readLE m f 1 = b)
    (version : readLE m (r 10) 4 = BitVec.ofNat 64 v.toNat)
    (u2 : u 2 = r 2 + 18446744073709551136#64) (u27 : u 27 = G.thread)
    (fail : (∀ ins outs wits lock rest, ¬TxParts b c bs ins outs wits lock rest) →
      ∀ q heap t N, q 10 ≠ 0#64 → ArenaMade G m₀ heap (r 8) old N t → out q heap)
    (next : ∀ ins outs wits lock rest, TxParts b c bs ins outs wits lock rest →
      ∀ (q : Nat → Word) heap t N, q 10 = 0#64 →
        (∀ tx : Tx, (slots tx).map (·.input) = ins → (slots tx).map (·.witness) = wits →
          tx.body.outputs = outs → tx.body.version = v → tx.body.lockTime = lock →
          TxDone G S m₀ heap (r 10) (r 12) (r 8) old N cost spare tx rest t) → out q heap) :
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 532#64, u, m⟩
      (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  have short := st.short
  refine leads_inputs site st count none u2 u27 reserve
    (fun no => fail fun _ _ _ _ _ ⟨_, _, _, h, _⟩ => by rw [no] at h; cases h) ?_
  intro A P ins r₁ heap₁ t₁ ps k₁ v₁ found₁ st₁ read₁ blank₁ saved₁ sub₁ msg₁ msg₁' used₁ total₁
    v2 v27
  refine leads_outputs site st₁ total₁ v2 v27 reserve
    (fun no => fail fun _ _ _ _ _ ⟨_, _, _, h, h', _⟩ => by
      rw [found₁] at h; cases h; rw [no] at h'; cases h') ?_
  intro B O outs r₂ heap₂ t₂ qs k₂ v₂ found₂ st₂ read₂ saved₂ sub₂ msg₂ msg₂' used₂ total₂ v2 v27
    v6 v11
  replace read₁ := read₁.same (saved₂ _ (List.mem_append_right _ (.head _)))
    (saved₂ _ (List.mem_append_right _ (.tail _ (.head _))))
    (fun q mem => saved₂ q (List.mem_append_left _ mem)) sub₂ msg₂'
  have blank₂ : ∀ j < ins.length, InputBlank (A + BitVec.ofNat 64 (96 * j)) heap₂ := by
    intro j lt i low
    have same := saved₂ _ (List.mem_append_right _ (.head _))
    refine Eq.trans ?_ (blank₁ j lt i low)
    refine Same.byte (n := 24) (fun x hit => same x ?_) low
    refine RV64.Chain.part_slice (o := 96 * j) (k := 96) (by omega) x ?_
    exact Part.at_ (s := (_, 96)) 64#64 24 (by simp) x hit
  have value₂ : readLE heap₂ f 1 = b :=
    ((saved₂ (f, 1) (by simp)).read (fun _ => id)).trans
      (((saved₁ (f, 1) (by simp)).read (fun _ => id)).trans value)
  have version₂ : readLE heap₂ (r 10) 4 = BitVec.ofNat 64 v.toNat :=
    (msg₂.read (by region)).trans ((msg₁.read (by region)).trans version)
  have few₂ : t₂.used + r₂.length ≤ 4000000 := st₂.short
  have behind : ∀ wits r₃,
      (b = 0#64 ∧ wits = List.replicate ins.length ⟨[], by simp⟩ ∧ r₃ = r₂ ∨
        b ≠ 0#64 ∧ decodeElems ins.length r₂ = some (wits, r₃) ∧ ∃ w ∈ wits, w.NonEmpty) →
      BehindWitnesses G S r ws cost spare m₀ heap₂ f A P B O pc [(f, 1)] ins outs.val ps qs t₂
        wits r₃ out := by
    intro wits r₃ parts heap₃ t₃ D Q k₃ v₃ st₃ read₃ msg₃ saved₃ sub₃ used₃ v2 v27 v11
    have few₃ : t₃.used + r₃.length ≤ 4000000 := st₃.short
    refine leads_scripts site st₃ read₃ ?_ ?_ (by omega) reserve v2 v27 v11
      (fun no => fail fun _ _ _ _ _ ⟨_, _, _, h, h', h'', last⟩ => ?_) ?_
    · intro w mem
      rcases parts with ⟨-, rfl, -⟩ | ⟨-, items, -⟩
      · obtain rfl := List.eq_of_mem_replicate mem
        decide
      · have := witnesses_few items w mem
        omega
    · rw [txCells_bytes read₃.count, used₃, used₂, used₁]
      omega
    · rw [found₁] at h
      cases h
      rw [found₂] at h'
      cases h'
      rcases parts with ⟨zero, rfl, rfl⟩ | ⟨one, items, some⟩ <;>
        rcases h'' with ⟨zero', rfl, rfl⟩ | ⟨one', items', some'⟩
      · rw [no] at last
        cases last
      · exact one' zero
      · exact one zero'
      · rw [items] at items'
        cases items'
        rw [no] at last
        cases last
    · intro lock rest q heap N locked q10 done
      refine next ins outs wits lock rest ⟨_, _, _, found₁, found₂, parts, locked⟩ q heap t₃ N q10
        fun tx one two three four five => ?_
      exact done tx one two (congrArg Subtype.val three) (by
        rw [four]
        exact (msg₃.read (by region)).trans version₂) five
  by_cases zero : b = 0#64
  · subst zero
    exact leads_noWitness (W := [(f, 1)]) site st₂ read₁ blank₂ read₂ shown value₂ v2 v27 v11
      (behind _ _ (.inl ⟨rfl, rfl, rfl⟩))
  · refine leads_witnesses (W := [(f, 1)]) site st₂ read₁ read₂ shown (by rwa [value₂]) reserve
      v2 v6
      v27 v11 (fun no => fail fun _ _ _ _ _ ⟨_, _, _, h, h', h'', last⟩ => ?_)
      fun wits r₃ items some => behind _ _ (.inr ⟨zero, items, some⟩)
    rw [found₁] at h
    cases h
    rw [found₂] at h'
    cases h'
    rcases h'' with ⟨zero', -⟩ | ⟨-, items, some⟩
    · exact zero zero'
    · exact no _ _ items some

end BtcLean.Impl.ISA.RV64.Decode
