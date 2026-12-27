import BtcLean.Impl.ISA.RV64.Decode.StackLoop
import BtcLean.Impl.ISA.RV64.Decode.StacksRead

/-!
  # The witnesses of all inputs in btcd's transaction reader

  Checked claims:

  * `leads_stacks`: the loop reads the witnesses of all inputs or returns an error.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Wide Go

variable {G : Program} {S : Given} {r pool : Nat → Word} {start m₀ : Memory}
  {ws old W R : List (Word × Nat)} {f A P pc : Word} {cost spare c : Nat}
  {out : (Nat → Word) → Memory → Prop}

/-- One of the slices of the witnesses of the first `c` inputs has the address `x`. -/
def InStacks (A : Word) (c : Nat) (x : Word) : Prop := ∃ j < c, Hits (stackCell A j) x

/-- The loop reads the witnesses of the last `n` inputs. -/
theorem leads_stacks (site : TxSite G S pool r start ws old)
    (perm : W.Perm ((A, 96 * c) :: R)) (cells : (P, 8 * c) ∈ R)
    (rows : Owned G.p.readable G.p.writable 8 (A, 96 * c))
    (ptrs : Owned G.p.readable G.p.writable 8 (P, 8 * c)) (few : c < 2 ^ 32)
    (reserve : 8 * G.fee ≤ spare) :
    ∀ n i, i + n = c → ∀ (k : Nat) (m : Memory) (s : Arena) (bs : List UInt8) (u : Nat → Word)
      (xs : List WitnessStack) (D : Nat → Word) (Q : Nat → Nat → Word),
    TxState G S r ⟨r 2, ws, cost, m₀⟩ f 64 spare k (stackRanges D xs ++ W) m s bs →
    xs.length = i → StacksRead G m A s.kept xs D Q →
    (∀ j < c, readLE m (P + BitVec.ofNat 64 (8 * j)) 8 = A + BitVec.ofNat 64 (96 * j)) →
    StackRegs G r P c i s.used u m →
    (decodeElems (α := WitnessStack) n bs = none → ∀ q heap t N, q 10 ≠ 0#64 →
      ArenaMade G m₀ heap (r 8) old N t → out q heap) →
    (∀ (ys : List WitnessStack) rest heap t D' Q' k' v, decodeElems n bs = some (ys, rest) →
      TxState G S r ⟨r 2, ws, cost, m₀⟩ f 64 spare k' (stackRanges D' (xs ++ ys) ++ W) heap t
        rest → StacksRead G heap A t.kept (xs ++ ys) D' Q' → Same (r 10, 64) m heap →
      (∀ q ∈ s.kept, Same q m heap) → Outside W (InStacks A c) m heap →
      Inside s.kept t.kept →
      t.used = s.used + (ys.map fun y => (y.val.map fun z => z.val.length).sum).sum →
      StackRegs G r P c c t.used v heap →
      Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 3004#64, v, heap⟩
        (Returned G ⟨pc, r, m₀⟩ ws cost out)) →
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 3004#64, u, m⟩
      (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  intro n
  induction n with
  | zero =>
    intro i eq k m s bs u xs D Q st len wits table regs fail next
    obtain rfl : i = c := eq
    exact next [] bs m s D Q k u rfl (by rwa [List.append_nil]) (by rwa [List.append_nil])
      (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun q mem x hit => ⟨q, mem, hit⟩) rfl regs
  | succ n ih =>
    intro i eq k m s bs u xs D Q st len wits table regs fail next
    have lt : i < c := by omega
    have pairs := st.pairs
    obtain ⟨-, -, others⟩ := List.pairwise_append.mp pairs
    have perm' : (stackRanges D xs ++ W).Perm ((A, 96 * c) :: (stackRanges D xs ++ R)) :=
      (perm.append_left _).trans List.perm_middle
    refine leads_stackStep site st perm' (List.mem_append_right _ cells) rows ptrs lt few
      (table i lt) reserve regs (fun none => fail ?_) ?_
    · change Codec.decode (α := WitnessStack) bs = _ at none
      simp only [decodeElems, Option.bind_eq_bind, none, Option.bind_none]
    intro w rest d heap t ps k' v found st' rows' items ptr size cap tx kept other inside used regs'
    change Codec.decode (α := WitnessStack) bs = _ at found
    have inA {j : Nat} (lt : j < c) {x : Word} (hit : Hits (stackCell A j) x) :
        Hits (A, 96 * c) x := by
      rw [stackCell_eq] at hit
      exact RV64.Chain.part_slice (by omega) x hit
    have wits' := wits.same (heap := heap) (K' := t.kept) ?_ ?_ kept inside
    rotate_left
    · intro j low x hit
      refine other _ (perm'.mem_iff.mpr (.head _)) x (inA (by omega) hit) ?_
      change ¬ Hits (stackCell A i) x
      rw [stackCell_eq] at hit ⊢
      exact parts_apart (n := 96 * c) (by omega) (by omega) (by omega) (by omega) x hit
    · intro q mem x hit
      refine other q (List.mem_append_left _ mem) x hit fun hit' => ?_
      exact others q mem _ (perm.mem_iff.mpr (.head _)) x hit (inA lt hit')
    subst len
    replace wits' := wits'.snoc ptr size cap rows' items
    have order : ((d, 24 * w.val.length) :: (stackRanges D xs ++ W)).Perm
        (stackRanges (fun j => if j < xs.length then D j else d) (xs ++ [w]) ++ W) := by
      rw [stackRanges_snoc, List.append_assoc]
      exact List.perm_middle.symm
    refine ih (xs.length + 1) (by omega) k' heap t rest v (xs ++ [w]) _ _ (st'.over
      (fun q mem _ hit => ⟨q, order.mem_iff.mpr mem, hit⟩)
      ((order.pairwise_iff fun h => h.symm).mp st'.pairs)) (by simp) wits' ?_ regs' ?_ ?_
    · intro j low
      refine .trans (Same.read (r := (P, 8 * c)) (fun x hit => ?_)
        (RV64.Chain.part_slice (by omega))) (table j low)
      refine other _ (List.mem_append_right _ (perm.mem_iff.mpr (.tail _ cells))) x hit
        fun hit' => ?_
      exact ((List.pairwise_cons.mp ((perm.pairwise_iff fun h => h.symm).mp
        (List.pairwise_append.mp pairs).2.1)).1 _ cells) x (inA lt hit') hit
    · intro none
      refine fail ?_
      simp only [decodeElems, Option.bind_eq_bind, found, Option.bind_some, none, Option.bind_none]
    · intro ys rest' heap' t' D' Q' k'' v' found' st'' wits'' tx' kept' other' inside' used' regs''
      refine next (w :: ys) rest' heap' t' D' Q' k'' v' ?_ (by simpa using st'')
        (by simpa using wits'') (fun y hit => (tx' y hit).trans (tx y hit)) ?_ ?_ ?_ ?_ regs''
      · simp only [decodeElems, Option.bind_eq_bind, found, Option.bind_some, found',
          Option.pure_def]
      · intro q mem y hit
        refine .trans ?_ (kept q mem y hit)
        obtain ⟨q', one, two⟩ := inside q mem y hit
        exact kept' q' one y two
      · intro q mem x hit off
        exact (other' q mem x hit off).trans (other q (List.mem_append_right _ mem) x hit
          fun hit' => off ⟨_, lt, hit'⟩)
      · intro q mem y hit
        obtain ⟨q', one, two⟩ := inside q mem y hit
        exact inside' q' one y two
      · rw [used', used, List.map_cons, List.sum_cons, Nat.add_assoc]

end BtcLean.Impl.ISA.RV64.Decode
