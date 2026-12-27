import BtcLean.Impl.ISA.RV64.Chain.CoinRuntime
import BtcLean.Impl.ISA.RV64.Chain.Go.MoveInto
import BtcLean.Impl.ISA.RV64.Chain.Go.SpentAt

/-!
  # Copying a spent coin of btcd on RV64

  Checked claims:
  * `leads_spentCopy`: `connectTransaction` copies a coin into the slice of spent coins.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {r u : Nat → Word} {m start heap : Memory}
  {t : CoinTable} {n N height : Nat} {p sp a h d x v : Word} {hs ks ws w new : List (Word × Nat)}
  {A : Activation} {post : State → Prop} {depth k : Nat} {e : CoinEntry} {l : List Coin}

/-- The ranges that `connectTransaction` writes, apart from the coins, the ids and the spent
coins. The caller has the stack pointer `x`. -/
abbrev connectTxWrites (x : Word) : List (Word × Nat) :=
  [(x + 18446744073709551432#64, 184), (x + 8#64, 32)]

/-- The ranges that it relies on. The view is at `v`. -/
abbrev connectTxHolds (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551432#64, 184), (x + 8#64, 32), (v, 8)]

/-- The coinbase flag of an entry. -/
theorem flag_first (e : CoinEntry) : 0 < (BitVec.ofNat 64 (flagByte e) &&& 1#64).toNat ↔
    e.coin.provenance.coinbase = true := by
  unfold flagByte
  cases e.coin.provenance.coinbase <;> cases e.spent <;> cases e.modified <;> cases e.fresh <;>
    decide

/-- The slots of the frame and the arguments that stay. -/
abbrev connectTxSlots (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551432#64, 8), (x + 18446744073709551512#64, 24),
    (x + 18446744073709551592#64, 8), (x + 8#64, 32), (v, 8)]

/-- The state behind the spent coin. -/
structure SpentPushed (G : Program) (S : Given) (A : Activation) (x v : Word) (depth : Nat)
    (new hs : List (Word × Nat)) (k : Nat) (h d : Word) (l : List Coin) (n N : Nat) (m : Memory)
    (a : Word) (q : Nat → Word) (heap : Memory) : Prop where
  /-- The stack pointer. -/
  top : q 2 = x + 18446744073709551432#64
  /-- The goroutine. -/
  thread : q 27 = G.thread
  /-- The entry. -/
  entry : q 5 = a
  /-- The slice header. -/
  header : q 6 = h
  /-- The run goes on. -/
  now : Now G S A (x + 18446744073709551432#64) depth (connectTxWrites x) (connectTxHolds x v) new k
    heap
  /-- The coins and the ids. -/
  pool : Pool G S A (x + 18446744073709551432#64) (connectTxHolds x v) hs heap
  /-- They stay as they are. -/
  bytes : ∀ s ∈ hs, Same s m heap
  /-- The slice. -/
  other : Pool G S A (x + 18446744073709551432#64) (connectTxHolds x v) [(h, 24), (d, 40 * N)] heap
  /-- It has one more coin. -/
  slice : SpentSlice G S heap h d l n N
  /-- The other slots stay. -/
  slots : ∀ s ∈ connectTxSlots x v, Same s m heap

set_option maxRecDepth 65536 in
/-- The copy of the coin into the array. -/
theorem leads_spentCopy (code : Linked G.p BtcdCoinsRV64.image heap)
    (now : Now G S A (x + 18446744073709551432#64) depth (connectTxWrites x) (connectTxHolds x v)
      new k heap)
    (pool : Pool G S A (x + 18446744073709551432#64) (connectTxHolds x v)
      (hs ++ [(h, 24), (d, 40 * N)]) heap)
    (far : ∀ s ∈ hs, Away s [(h, 24), (d, 40 * N)])
    (frame : Owned G.p.readable G.p.writable 8 (x + 18446744073709551432#64, 184))
    (_ : Away (x + 18446744073709551432#64, 184) [(x + 8#64, 32), (v, 8)])
    (slice : SpentSlice G S m h d l (n + 1) N)
    (coin : SpentOutAt G S heap (x + 18446744073709551536#64) e.coin)
    (data : readLE heap h 8 = d)
    (len : readLE heap (h + 8#64) 8 = BitVec.ofNat 64 (l.length + 1))
    (cap : readLE heap (h + 16#64) 8 = BitVec.ofNat 64 N) (before : Same (d, 40 * N) m heap)
    (bytes : ∀ s ∈ hs, Same s m heap) (slots : ∀ s ∈ connectTxSlots x v, Same s m heap)
    (saved : readLE heap (x + 18446744073709551576#64) 8 = a)
    (top : r 2 = x + 18446744073709551432#64) (thread : r 27 = G.thread) (at6 : r 6 = h)
    (at11 : r 11 = d + BitVec.ofNat 64 (40 * l.length))
    (at12 : r 12 = x + 18446744073709551536#64) :
    Leads G.p G.lib ⟨0x2f2652#64, r, heap⟩ fun t => t.pc = 0x2f267c#64 ∧
      SpentPushed G S A x v depth new hs k h d (l ++ [e.coin]) n N m a t.regs t.mem := by
  delta connectTxWrites connectTxHolds connectTxSlots at *
  have still := now.world.still
  have skirts := now.skirts
  have cells := slice.cells
  have apart := slice.apart
  have small := slice.small
  have room := slice.room
  have clear : Away (d, 40 * N) _ := pool.away _ (List.mem_append_right _ (.tail _ (.head _)))
  have clear' : Away (h, 24) _ := pool.away _ (List.mem_append_right _ (.head _))
  have part : Part (d + BitVec.ofNat 64 (40 * l.length), 40) (d, 40 * N) :=
    spent_part (by omega) small
  have own := spent_owned (i := l.length) (by omega) small cells
  have push := fun mem => slice.push (heap := mem) (c := e.coin)
  generalize d + BitVec.ofNat 64 (40 * l.length) = y at *
  have clear₁ : Away (y, 40) [(x + 18446744073709551432#64, 184), (x + 8#64, 32), (v, 8)] :=
    fun s mem => apart_parts (clear s mem) part .refl
  have clear₂ : Apart (h, 24) (y, 40) := apart_parts apart .refl part
  go_run 0x1fc
  refine leads_name (fun last => Changes [(y, 40)] heap last ∧
    Copy heap last y (x + 18446744073709551536#64) 40)
    ⟨by region, copy_words (n := 5) fun j lt => ?_⟩ ?_
  · interval_cases j <;> simp only [Nat.reduceMul, BitVec.add_assoc, addLiterals, readMemory]
  intro last ⟨stores, copy⟩
  have writes : Changes [(d, 40 * N)] heap last := fun z off => stores z (outside_iff.mpr
    fun s one hit => outside_iff.mp off _ (.head _) (part z (List.mem_singleton.mp one ▸ hit)))
  have same : ∀ s, Apart s (y, 40) → Same s heap last := fun s off => same_off stores
    (away_cons off away_nil)
  obtain ⟨now, pools⟩ := now.commit pool (writes.mono (by simp))
  have head : Same (h, 24) heap last := same _ clear₂
  refine .done ⟨rfl, by simp only [↓readPut], by simp only [↓readPut],
    by simp only [↓readPut], by simp only [↓readPut], now, pools.split.1,
    fun s one => same_trans (bytes s one) (same s ?_), pools.split.2,
    push last ((head.read (by region)).trans data) ((head.read (by region)).trans len)
      ((head.read (by region)).trans cap) (fun s one off => ?_) (coin.copy copy),
    fun s one => same_trans (slots s one) (same s ?_)⟩
  · exact apart_parts (far s one _ (.tail _ (.head _))) .refl part
  · exact fun z hit => (same s off z hit).trans (before z (one z hit))
  · revert s
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> region

end BtcLean.Impl.ISA.RV64.Chain
