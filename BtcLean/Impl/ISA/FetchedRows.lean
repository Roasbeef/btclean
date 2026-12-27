import BtcLean.Impl.ISA.LentBytes
import BtcLean.Impl.ISA.SpentRows

/-!
  # The table of spent outputs during the loop of fetchPrevOuts

  fetchPrevOuts calls the method FetchPrevOutput of the caller's fetcher for
  each input. The fetcher can return a record that it holds, or it can allocate
  a new one, as btcd does during block validation. The table is a new object of
  fetchPrevOuts. The records lie outside its frame and outside the table.

  Checked claims:
  * A record that the fetcher returns is such a record.
  * A block that changes only the frame keeps the entries.
  * A store to the next entry extends the filled part.
-/

namespace BtcLean.Impl.ISA.SigHashes

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

/-- The outpoint in the 36 bytes at `at_`. -/
def pointAt (m : Memory) (at_ : Word) : OutPoint := (TxRead.input m at_).prevout

/-- A byte of a record that a callee returned: an input of the caller, or a
byte that the callee took from the heap. -/
structure Handed (p : Permissions) (H : GoHeap) (I : Word → Prop) (m heap : Memory) (x : Word) :
    Prop where
  /-- It can be read. -/
  read : p.readable x
  /-- Its origin. -/
  from_ : I x ∨ ¬H.live m x ∧ H.live heap x

/-- The byte is an input, or no object used it in the memory `first`. -/
def Unowned (H : GoHeap) (I : Word → Prop) (first : Memory) (x : Word) : Prop :=
  I x ∨ ¬H.live first x

/-- The function may read this byte, and it lies outside the table of `n` bytes
at `q`. It is an input, or a callee took it from the heap after `first`. -/
def Apart (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop) (first : Memory)
    (q : Word) (n : Nat) (m : Memory) (x : Word) : Prop :=
  Lent p H a m x ∧ n ≤ (x - q).toNat ∧ Unowned H I first x

variable {p : Permissions} {C : GoAssert} {H : GoHeap} {a : StackArea} {g q at_ row : Word}
  {n k most cost : Nat} {I : Word → Prop} {start first m heap : Memory} {rs : List (Nat × Nat)}
  {out : TxOut} {outs : List TxOut}

/-- The outpoint depends only on its 36 bytes. -/
theorem pointAt_same {b : Word} (same : ∀ j, j < 36 → heap (b + word j) = m (row + word j)) :
    pointAt heap b = pointAt m row := by
  have id : ShaReply.argument heap b 32 = ShaReply.argument m row 32 := by
    unfold ShaReply.argument
    congr 1
    funext i
    have small : i.val < 32 := i.isLt
    exact congrArg UInt8.ofBitVec (same i (by omega))
  have index : readLE heap (b + 32) 4 = readLE m (row + 32) 4 := by
    have shift (c : Word) (i : Nat) : c + 32 + BitVec.ofNat 64 i = c + word (32 + i) := by
      rw [BitVec.add_assoc]
      exact congrArg (c + ·) (BitVec.ofNat_add 32 i).symm
    have word (n : Nat) (le : n ≤ 4) : readLE heap (b + 32) n = readLE m (row + 32) n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [readLE, readLE, ih (by omega), shift, shift, same _ (by omega)]
    exact word 4 (Nat.le_refl 4)
  have left : (pointAt heap b).txid.val = (pointAt m row).txid.val := id
  have right : (pointAt heap b).vout = (pointAt m row).vout :=
    congrArg (fun w : Word => UInt32.ofBitVec (w.truncate 32)) index
  revert left right
  generalize pointAt heap b = one
  generalize pointAt m row = two
  intro left right
  obtain ⟨⟨_, _⟩, _⟩ := one
  obtain ⟨⟨_, _⟩, _⟩ := two
  cases left
  cases right
  rfl

/-- A returned record is outside the frame and the table. -/
theorem Handed.apart {x : Word} (h : Handed p H I m heap x) (f : GoFrame p H a g I start m)
    (f' : GoFrame p H a g I start heap) (own : GoOwned p H a I q n m)
    (grown : H.Grown cost first m) : Apart p H a I first q n heap x := by
  rcases h.from_ with mem | ⟨free, used⟩
  · exact ⟨.input f' h.read mem, own.apart x mem, .inl mem⟩
  refine ⟨.fresh f h.read free used, ?_, .inr fun old => free (grown.live x old)⟩
  by_contra! inside
  have busy := (own.safe.2 _ inside).live
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at busy
  exact free busy

/-- A block that changes only the frame keeps the filled part. -/
theorem rows_after (h : SpentRows (Apart p H a I first q (8 * outs.length) m) m q outs most k)
    (f : GoFrame p H a g I start m) (own : GoOwned p H a I q (8 * outs.length) m)
    (e : GoEffect p C H a.sp (GoLocals.parts a rs) cost m heap)
    (inner : ∀ r ∈ rs, r.1 + r.2 ≤ a.top) :
    SpentRows (Apart p H a I first q (8 * outs.length) heap) heap q outs most k := by
  refine h.kept (fun x mem => ?_) fun j lt _ => ?_
  · obtain ⟨lent, same⟩ := mem.1.after f e inner
    exact ⟨⟨lent, mem.2⟩, same⟩
  exact e.read (own.safe.field (8 * j) 8 (by omega))
    ((own.parts f inner).field (8 * j) 8 (by omega))

/-- The store of a returned record fills the next entry. -/
theorem rows_store (h : SpentRows (Apart p H a I first q (8 * outs.length) m) m q outs most k)
    (own : GoOwned p H a I q (8 * outs.length) m) (lt : k < outs.length)
    (one : OutputAt (Apart p H a I first q (8 * outs.length) m) m at_ outs[k] most) :
    SpentRows (Apart p H a I first q (8 * outs.length) (storeLE 8 m (q + word (8 * k)) at_))
      (storeLE 8 m (q + word (8 * k)) at_) q outs most (k + 1) := by
  have writes : Changes [(q, 8 * outs.length)] m (storeLE 8 m (q + word (8 * k)) at_) :=
    .store (List.mem_singleton_self _) (by omega) rfl _ _
  have keep (x : Word) (mem : Apart p H a I first q (8 * outs.length) m x) :
      Apart p H a I first q (8 * outs.length) (storeLE 8 m (q + word (8 * k)) at_) x ∧
        storeLE 8 m (q + word (8 * k)) at_ x = m x := by
    obtain ⟨lent, same⟩ := mem.1.beside own writes mem.2.1
    exact ⟨⟨lent, mem.2⟩, same⟩
  have small := own.read.1
  refine (h.kept keep fun j lt' early => ?_).next fun _ => ?_
  · refine DisjointRead.read_store (fun i hi => ?_) _ _
    rw [word, word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have := q.isLt
    omega
  rw [Scan.read_eight]
  exact one.kept keep

end BtcLean.Impl.ISA.SigHashes
