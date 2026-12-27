import BtcLean.Impl.ISA.RV64.Decode.CutAny
import BtcLean.Impl.ISA.RV64.Decode.ItemLoop
import BtcLean.Impl.ISA.RV64.Decode.ItemsRead

/-!
  # All witness items of one input in btcd's transaction reader

  Checked claims:

  * `leads_items`: the loop reads all witness items of one input or returns an error.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Wide Go

variable {G : Program} {S : Given} {r pool : Nat → Word} {start m₀ : Memory}
  {ws old R : List (Word × Nat)} {f d e pc : Word} {cost rate spare n : Nat}
  {out : (Nat → Word) → Memory → Prop}

/-- The loop reads the last `c` witness items. -/
theorem leads_items (site : TxSite G S pool r start ws old)
    (rows : Owned G.p.readable G.p.writable 8 (d, 24 * n)) (has : (e, 96) ∈ R)
    (shown : Shown G.p.readable 8 (e, 96)) (few : n < 2 ^ 32) (two : 2 ≤ rate)
    (reserve : 8 * G.fee ≤ spare) :
    ∀ c i, i + c = n → ∀ (k : Nat) (m : Memory) (s : Arena) (bs : List UInt8) (u : Nat → Word)
      (xs : List (CountedList UInt8)) (ps : Nat → Word),
    TxState G S r ⟨r 2, ws, cost, m₀⟩ f rate spare k ((d, 24 * n) :: R) m s bs →
    xs.length = i → ItemsRead G m d s.kept xs ps → ItemRegs G r d e n i s.used u m →
    (decodeElems (α := CountedList UInt8) c bs = none → ∀ q heap t N, q 10 ≠ 0#64 →
      ArenaMade G m₀ heap (r 8) old N t → out q heap) →
    (∀ (ys : List (CountedList UInt8)) rest heap t ps' k' v, decodeElems c bs = some (ys, rest) →
      TxState G S r ⟨r 2, ws, cost, m₀⟩ f rate spare k' ((d, 24 * n) :: R) heap t rest →
      ItemsRead G heap d t.kept (xs ++ ys) ps' →
      (∀ q ∈ (r 10, 64) :: (s.kept ++ R), Same q m heap) → Inside s.kept t.kept →
      t.used = s.used + (ys.map fun y => y.val.length).sum →
      Same (r 2 + 18446744073709551416#64, 16) m heap →
      Same (r 2 + 18446744073709551552#64, 8) m heap → ItemRegs G r d e n n t.used v heap →
      Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 3258#64, v, heap⟩
        (Returned G ⟨pc, r, m₀⟩ ws cost out)) →
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 3258#64, u, m⟩
      (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  intro c
  induction c with
  | zero =>
    intro i eq k m s bs u xs ps st len items regs fail next
    obtain rfl : i = n := eq
    exact next [] bs m s ps k u rfl st (by rwa [List.append_nil]) (fun _ _ _ _ => rfl)
      (fun q mem x hit => ⟨q, mem, hit⟩) rfl (fun _ _ => rfl) (fun _ _ => rfl) regs
  | succ c ih =>
    intro i eq k m s bs u xs ps st len items regs fail next
    have lt : i < n := by omega
    have pairs := st.pairs
    have fit : 24 * i + 24 ≤ 24 * n := by omega
    obtain ⟨L, apart, sub, over, others⟩ := exists_cut (.refl _) pairs fit (by omega)
    refine leads_itemStep site (st.over sub apart) rows (others _ has) shown lt few two reserve
      regs (fun none => fail ?_) ?_
    · simp only [decodeElems, Option.bind_eq_bind, none, Option.bind_none]
    intro x rest heap t p k' v found st' field same inside text shown' used slots cell regs'
    have kept q (mem : q ∈ s.kept) := same q (.tail _ (List.mem_append_left _ mem))
    have other : Except ((d, 24 * n) :: R) (d + BitVec.ofNat 64 (24 * i), 24) m heap :=
      .of_cut over fun q mem => same q (.tail _ (List.mem_append_right _ mem))
    have before : Same (d, 24 * xs.length) m heap := by
      subst len
      refine fun x hit => other _ (.head _) x ?_ ?_ <;>
      · unfold Hits at *
        dsimp only at *
        bv_omega
    have items' := (items.same before kept inside).snoc (x := x) (p := p) (by rwa [len]) text shown'
    refine ih (i + 1) (by omega) k' heap t rest v (xs ++ [x]) _ (st'.over over pairs)
      (by simp [len]) items' regs' ?_ ?_
    · intro none
      refine fail ?_
      simp only [decodeElems, Option.bind_eq_bind, found, Option.bind_some, none, Option.bind_none]
    · intro ys rest' heap' t' ps' k'' v' found' st'' items'' same' inside' used' slots' cell' regs''
      refine next (x :: ys) rest' heap' t' ps' k'' v' ?_ st'' (by simpa using items'') ?_ ?_ ?_
        (fun y hit => (slots' y hit).trans (slots y hit))
        (fun y hit => (cell' y hit).trans (cell y hit)) regs''
      · simp only [decodeElems, Option.bind_eq_bind, found, Option.bind_some, found',
          Option.pure_def]
      · refine List.forall_mem_cons.mpr ⟨fun y hit => ?_, fun q mem y hit => ?_⟩
        · exact (same' _ (.head _) y hit).trans (same _ (.head _) y hit)
        rcases List.mem_append.mp mem with mem | mem
        · refine .trans ?_ (kept q mem y hit)
          obtain ⟨q', one, two⟩ := inside q mem y hit
          exact same' q' (.tail _ (List.mem_append_left _ one)) y two
        · refine (same' q (.tail _ (List.mem_append_right _ mem)) y hit).trans ?_
          exact same q (.tail _ (List.mem_append_right _ (others q mem))) y hit
      · intro q mem y hit
        obtain ⟨q', one, two⟩ := inside q mem y hit
        exact inside' q' one y two
      · rw [used', used, List.map_cons, List.sum_cons, Nat.add_assoc]

end BtcLean.Impl.ISA.RV64.Decode
