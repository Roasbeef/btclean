import BtcLean.Impl.ISA.RV64.Chain.BestFlush
import BtcLean.Impl.ISA.RV64.Chain.SwitchBlock

/-!
  # The status of the nodes of a reorganization

  verifyReorganizationValidity sets one bit for each block that it has checked. If a check
  fails, it sets another bit for this block, and a third one for the blocks behind it.

  Checked claims:
  * `raise_nil`, `raise_known`, `raise_push`: how the status of the nodes changes.
  * `raise_out`: other nodes keep their status.
  * `Upward.nodup`: the nodes of a chain differ.
  * `fresh_take`: a node is not among the ones before it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The bits `b` are set for each of these nodes. -/
def raise (W : Word → Word) (xs : List Word) (b : Word) : Word → Word :=
  fun x => if x ∈ xs then (W x ||| b) &&& 255#64 else W x

variable {G : Program} {C : CoinView} {S : Given} {stored : Hash256 → Option BtcLean.Block}
  {W : Word → Word} {xs vs : List Word} {v b : Word} {bs F : List BtcLean.Block}

/-- No node changes. -/
theorem raise_nil : raise W [] b = W := funext fun x => by
  rw [raise, ite_eq_right (List.not_mem_nil)]

/-- The other nodes keep their status. -/
theorem raise_out (out : v ∉ xs) : raise W xs b v = W v := by rw [raise, ite_eq_right out]

/-- One more node has the bits. -/
theorem raise_push (out : v ∉ xs) :
    withFlag (raise W xs b) v b = raise W (xs ++ [v]) b := funext fun x => by
  rw [withFlag, Function.update_apply]
  by_cases eq : x = v
  · subst eq
    simp only [raise, out, ite_true, ite_false, List.mem_append, List.mem_singleton, or_true]
  · simp only [raise, eq, ite_false, List.mem_append, List.mem_singleton, or_false]

/-- A node that has the bits already does not change. -/
theorem raise_known (out : v ∉ xs) (known : (W v ||| b) &&& 255#64 = W v) :
    raise W xs b = raise W (xs ++ [v]) b := funext fun x => by
  by_cases eq : x = v
  · subst eq
    simp only [raise, out, ite_true, ite_false, List.mem_append, List.mem_singleton, or_true, known]
  · simp only [raise, eq, List.mem_append, List.mem_singleton, or_false]

/-- The bit for a valid block is set already. A status is one byte. -/
theorem or_valid {w : Word} (valid : w &&& 2#64 ≠ 0#64) (byte : w.toNat < 256) :
    (w ||| 2#64) &&& 255#64 = w := by
  have byte : w < 256#64 := by rw [BitVec.lt_def]; exact byte
  bv_decide

/-- The nodes of a chain differ, because their heights differ. -/
theorem Upward.nodup (h : Upward G C S stored vs bs F) : vs.Nodup := by
  have height {j : Nat} (lt : j < vs.length) :
      readLE S.start (vs[j] + 56#64) 4 = BitVec.ofNat 64 (j + F.length + 1) ∧
        j + F.length + 1 < 2 ^ 31 := by
    have lt' : j < bs.length := h.1 ▸ lt
    have node := (h.2 j _ _ (List.getElem?_eq_getElem lt) (List.getElem?_eq_getElem lt')).node.1
    have size : (C.after ((bs.take j).reverse ++ F)).headers.length = j + F.length + 1 := by
      rw [after_length, List.length_append, List.length_reverse, List.length_take]
      omega
    rw [size] at node
    exact ⟨node.height, by have := node.low; omega⟩
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, low⟩ ⟨j, low'⟩ same
  dsimp only at same
  obtain ⟨one, small⟩ := height low
  obtain ⟨two, small'⟩ := height low'
  rw [same, two] at one
  have := congrArg BitVec.toNat one
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at this
  exact Fin.ext (by simp only; omega)

/-- A node is not among the ones before it. -/
theorem fresh_take {ws : List Word} {k : Nat} (h : ws.Nodup) (at_ : ws[k]? = some v) :
    v ∉ ws.take k := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp at_
  rw [← List.take_append_drop k ws, List.drop_eq_getElem_cons lt] at h
  exact fun mem => (List.nodup_append.mp h).2.2 _ mem _ (.head _) rfl

/-- The status of the nodes `ws` if the check of the block with index `k` has failed. Its node
is `v`. The nodes before it have the bit for valid blocks. The node `v` has the bit for a
failed check, and the nodes behind it have the bit for a failed ancestor. -/
def refuse (W : Word → Word) (ws : List Word) (k : Nat) (v : Word) : Word → Word :=
  raise (withFlag (raise W (ws.take k) 2#64) v 4#64) (ws.drop (k + 1)) 8#64

end BtcLean.Impl.ISA.RV64.Chain
