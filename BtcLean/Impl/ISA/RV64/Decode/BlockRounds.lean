import BtcLean.Impl.ISA.RV64.Decode.BlockAppend
import BtcLean.Impl.ISA.RV64.Decode.BlockEnd
import BtcLean.Impl.ISA.RV64.Decode.BlockFilled

/-!
  # The loop in btcd's block reader

  Checked claims:

  * `leads_blockRounds`: the loop reads all transactions, or the function returns an error.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BlockRules
open BtcLean.Serialize
open Wide Go

variable {G : Program} {S : Given} {r pool : Nat → Word} {m₀ : Memory} {cost₀ : Nat}
  {p a d : Word} {n : Nat} {h : BlockHeader} {out : (Nat → Word) → Memory → Prop}

/-- The first transaction and the others. -/
private theorem elems_next {left : Nat} {bs t : List UInt8} {tx : Tx}
    (one : Codec.decode bs = some (tx, t)) : decodeElems (left + 1) bs =
      (decodeElems (α := Tx) left t).map fun y => (tx :: y.1, y.2) := by
  rw [decodeElems, one]
  change (Option.bind (decodeElems left t) _) = _
  cases decodeElems (α := Tx) left t <;> rfl

/-- Without a first transaction there are none. -/
private theorem elems_first {left : Nat} {bs rest : List UInt8} {ys : List Tx}
    (all : decodeElems (left + 1) bs = some (ys, rest)) : ∃ tx t zs,
      Codec.decode bs = some (tx, t) ∧ decodeElems left t = some (zs, rest) ∧ ys = tx :: zs := by
  rcases one : (Codec.decode bs : Option (Tx × List UInt8)) with _ | ⟨tx, t⟩
  · rw [decodeElems, one] at all
    cases all
  · rw [elems_next one] at all
    obtain ⟨⟨zs, t'⟩, two, eq⟩ := Option.map_eq_some_iff.mp all
    cases eq
    exact ⟨tx, t, zs, rfl, two, rfl⟩

/-- The loop reads `left` more transactions, or the function returns an error. -/
theorem leads_blockRounds (lib : BlockLibrary G S pool) (args : BlockArgs G r)
    (ready : Ready G S r m₀ (blockRanges r) [] (blockDepth G + 296) cost₀) (left : Nat) :
    ∀ (txs : List Tx) (s : Arena) (N : List (Word × Nat)) (k cost : Nat) (heap M : Memory)
      (ws given : List (Word × Nat)) (bs : List UInt8) (u : Nat → Word),
      BlockLoop G S r m₀ ⟨r 2, ws, cost, M⟩ given p a d n h txs s N left k heap bs →
      txs.length + left = n → u 2 = r 2 + 18446744073709551320#64 → u 27 = G.thread →
      u 7 = BitVec.ofNat 64 txs.length → u 6 = BitVec.ofNat 64 n →
      ((∀ (ys : List Tx) rest, decodeElems left bs = some (ys, rest) → ∃ tx ∈ ys, slots tx = []) →
        ∀ q heap, q 10 ≠ 0#64 → out q heap) →
      (∀ (ys : List Tx) rest q heap N, decodeElems left bs = some (ys, rest) →
        (∀ tx ∈ ys, slots tx ≠ []) → q 10 = 0#64 →
        BlockFilled G S m₀ heap (r 10) (r 12) h (txs ++ ys) rest N → out q heap) →
      Leads G.p G.lib ⟨btcdRV64BlockDecodeBase + 696#64, u, heap⟩
        (Gave G ⟨btcdRV64BlockDecodeBase, r, M⟩ ws given cost out) := by
  induction left with
  | zero =>
    intro txs s N k cost heap M ws given bs u l all u2 u27 u7 u6 _ done
    have near := blockNext.loaded (l.vars.code .blockDecode)
    have few := l.few
    have paid := l.budget
    unfold blockBudget at paid
    go_run
    have full : txs.length = n := all
    rw [full, ite_eq_left le_rfl]
    refine leads_blockDone r u m₀ heap M p a d cost₀ cost k n s ws given N out lib ready
      l.toBlockHeld (by omega) u2 u27 fun q heap' q10 still same live => ?_
    refine done [] bs q heap' ((d, 8 * n) :: N) rfl (fun _ mem => nomatch mem) q10 ?_
    rw [List.append_nil]
    exact l.filled args.msg full still same live
  | succ left ih =>
    intro txs s N k cost heap M ws given bs u l all u2 u27 u7 u6 refused done
    refine leads_blockNext lib args ready l (by omega) u2 u27 u7 u6 (fun none => ?_) ?_
    · intro ws given M s N k q heap wrong top thread paid held
      refine leads_blockTxEnd r q m₀ heap M p a d cost₀ k k n s ws given N out lib ready held paid
        top thread fun w heap' w10 _ _ _ => refused (fun ys rest found => ?_) w heap' (w10 ▸ wrong)
      obtain ⟨tx, t, zs, one, _, rfl⟩ := elems_first found
      exact ⟨tx, .head _, none tx t one⟩
    · intro tx t one some x ws given M s N k q heap top thread l made index new
      refine leads_blockAppend lib args ready l made (by omega) top thread index new ?_
      intro q heap top thread q7 q6 l
      refine ih (txs ++ [tx]) s N k k heap M ws given t q l (by simp; omega) top thread q7 q6
        (fun none => refused fun ys rest found => ?_)
        fun ys rest q heap N found fine q10 filled => ?_
      · obtain ⟨tx', t', zs, one', two, rfl⟩ := elems_first found
        rw [one] at one'
        cases one'
        obtain ⟨tx', mem, empty⟩ := none zs rest two
        exact ⟨tx', .tail _ mem, empty⟩
      · refine done (tx :: ys) rest q heap N (by rw [elems_next one, found]; rfl)
          (List.forall_mem_cons.mpr ⟨some, fine⟩) q10 ?_
        rwa [List.append_assoc] at filled

end BtcLean.Impl.ISA.RV64.Decode
