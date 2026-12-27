import BtcLean.Impl.ISA.RV64.Chain.BtcdSpentCopy
import BtcLean.Impl.ISA.X86.Chain.CoinRuntime
import BtcLean.Impl.ISA.X86.Chain.Go.Midway
import BtcLean.Impl.ISA.X86.Chain.Go.MoveInto
import BtcLean.Impl.ISA.X86.Chain.Go.Commit

/-!
  # Copying a spent coin of btcd on x86-64

  Checked claims:
  * `leads_spentCopy`: `connectTransaction` copies a coin into the slice of spent coins.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now Pool SpentOutAt SpentSlice copy_halves same_off
  same_trans spent_owned spent_part)
open BtcLean.Impl.ISA.RV64.Chain (connectTxWrites)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r u : Nat → Word} {m start heap : Memory}
  {n N : Nat} {a h d : Word} {hs ws new : List (Word × Nat)} {depth k D cost : Nat}
  {e : CoinEntry} {l : List Coin} {g : Flags} {fs : Word}

/-- The ranges that `connectTransaction` relies on. The caller has the stack pointer `x`, and the
view is at `v`. -/
abbrev connectTxHolds (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551432#64, 184), (x + 8#64, 32), (x, 8), (v, 8)]

/-- The slots of the frame and the arguments that stay. -/
abbrev connectTxSlots (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551504#64, 16), (x + 18446744073709551584#64, 8), (x + 8#64, 32), (v, 8)]

/-- The state behind the spent coin. The function started with the registers `u`. -/
structure SpentPushed (G : Program) (S : Given) (u : Nat → Word) (start : Memory)
    (ws : List (Word × Nat)) (cost depth : Nat) (new hs : List (Word × Nat)) (k : Nat) (h d : Word)
    (l : List Coin) (n N : Nat) (m : Memory) (a : Word) (q : Nat → Word) (heap : Memory) :
    Prop where
  /-- The frame. -/
  mid : Midway G 176 u start q heap
  /-- The entry. -/
  entry : q 2 = a
  /-- The slice header. -/
  header : q 8 = h
  /-- The run goes on. -/
  now : Now G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551432#64) depth
    (connectTxWrites (u 4)) (connectTxHolds (u 4) (u 0)) new k heap
  /-- The coins and the ids. -/
  pool : Pool G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551432#64)
    (connectTxHolds (u 4) (u 0)) hs heap
  /-- They stay as they are. -/
  bytes : ∀ s ∈ hs, Same s m heap
  /-- The slice. -/
  other : Pool G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551432#64)
    (connectTxHolds (u 4) (u 0)) [(h, 24), (d, 40 * N)] heap
  /-- It has one more coin. -/
  slice : SpentSlice G.base S heap h d l n N
  /-- The other slots stay. -/
  slots : ∀ s ∈ connectTxSlots (u 4) (u 0), Same s m heap

set_option maxRecDepth 65536 in
/-- The copy of the coin into the array. -/
theorem leads_spentCopy (code : Linked G.p BtcdCoinsAMD64.image heap)
    (ready : Ready G S u start [(u 4 + 8#64, 32)] [(u 0, 8)] (G.deep + D) cost) (big : 184 ≤ D)
    (mid : Midway G 176 u start r heap)
    (now : Now G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551432#64) depth
      (connectTxWrites (u 4)) (connectTxHolds (u 4) (u 0)) new k heap)
    (pool : Pool G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551432#64)
      (connectTxHolds (u 4) (u 0)) (hs ++ [(h, 24), (d, 40 * N)]) heap)
    (far : ∀ s ∈ hs, Away s [(h, 24), (d, 40 * N)])
    (slice : SpentSlice G.base S m h d l (n + 1) N)
    (coin : SpentOutAt G.base S heap (u 4 + 18446744073709551528#64) e.coin)
    (data : readLE heap h 8 = d)
    (len : readLE heap (h + 8#64) 8 = BitVec.ofNat 64 (l.length + 1))
    (cap : readLE heap (h + 16#64) 8 = BitVec.ofNat 64 N) (before : Same (d, 40 * N) m heap)
    (bytes : ∀ s ∈ hs, Same s m heap) (slots : ∀ s ∈ connectTxSlots (u 4) (u 0), Same s m heap)
    (at2 : r 2 = a) (at3 : r 3 = d + BitVec.ofNat 64 (40 * l.length))
    (at1 : r 1 = u 4 + 18446744073709551528#64) (at8 : r 8 = h) :
    Leads G.p G.lib ⟨0x7bfe2e#64, r, g, heap, fs⟩ fun t => t.pc = 0x7bfe4a#64 ∧ t.fsBase = fs ∧
      SpentPushed G S u start ws cost depth new hs k h d (l ++ [e.coin]) n N m a t.regs t.mem := by
  delta connectTxWrites connectTxHolds connectTxSlots at *
  xgo_resume 176
  have cells : Owned (reads G.p) (writes G.p) 8 _ := slice.cells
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
  have clear₁ : Away (y, 40) [(u 4 + 18446744073709551432#64, 184), (u 4 + 8#64, 32), (u 4, 8),
      (u 0, 8)] := fun s mem => apart_parts (clear s mem) part .refl
  have clear₂ : Apart (h, 24) (y, 40) := apart_parts apart .refl part
  xgo_run 618
  refine leads_name (fun last => Changes [(y, 40)] heap last ∧
    Copy heap last y (u 4 + 18446744073709551528#64) 40) ⟨by region, by copy_halves 10⟩ ?_
  intro last ⟨stores, copy⟩
  have writes : Changes [(d, 40 * N)] heap last := fun z off => stores z (outside_iff.mpr
    fun s one hit => outside_iff.mp off _ (.head _) (part z (List.mem_singleton.mp one ▸ hit)))
  have same : ∀ s, Apart s (y, 40) → Same s heap last := fun s off => same_off stores
    (away_cons off away_nil)
  obtain ⟨now, pools⟩ := now.commit pool (writes.mono (by simp))
  have head : Same (h, 24) heap last := same _ clear₂
  refine .done ⟨rfl, rfl, by xgo_midway, by simp only [↓readPut],
    by simp only [↓readPut], now, pools.split.1,
    fun s one => same_trans (bytes s one) (same s ?_), pools.split.2,
    push last ((head.read (by region)).trans data) ((head.read (by region)).trans len)
      ((head.read (by region)).trans cap) (fun s one off => ?_) (coin.copy copy),
    fun s one => same_trans (slots s one) (same s ?_)⟩
  · exact apart_parts (far s one _ (.tail _ (.head _))) .refl part
  · exact fun z hit => (same s off z hit).trans (before z (one z hit))
  · revert s
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> region

end BtcLean.Impl.ISA.X86.Chain
