import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinBase
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointAt
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.SpentAt
import BtcLean.Impl.ISA.RV64.Chain.Coins.TempCoin
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
# What the virtual function `GetCoin` does for a coin cache

The function receives an outpoint and a coin object without a coin. It fills the object and
returns true if the view has a coin for the outpoint. Otherwise it returns false, and the object
has no block.

Checked claims:

* `leads_get`: a call of the function and the rest of its caller.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- A call of `GetCoin` for the outpoint `o` with `n` bytes of stack. -/
structure GetSite {p : Permissions} {H : Heap (Data p)} (B : CoinBase p H) (n : Nat)
    (r : Nat → Word) (coins : UtxoSet) (F : List (Word × Nat)) (o : OutPoint)
    (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack. -/
  stack : Owned p.readable p.writable 16 (r 2 - BitVec.ofNat 64 n, n)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - BitVec.ofNat 64 n) n
  /-- The stack is apart from the view. -/
  off : ∀ f ∈ F, Apart f (r 2 - BitVec.ofNat 64 n, n)
  /-- The view. -/
  view : B.holds (r 10) coins F m
  /-- There is room for one coin. -/
  room : ∃ k, B.room (r 10) m (k + B.cost)
  /-- The outpoint. -/
  point : OutPointAt p (r 11) o m
  /-- The call does not change the outpoint. -/
  still : Fixed p.writable (r 11, 36) ∨ H.Owned m (r 11) 36 ∧
    ∀ q ∈ F ++ [(r 2 - BitVec.ofNat 64 n, n), (r 12, 48)], Apart q (r 11, 36)
  /-- The program may use the caller's object. -/
  object : Owned p.readable p.writable 8 (r 12, 48)
  /-- The object is in use. -/
  objectTaken : H.Owned m (r 12) 48
  /-- It is apart from the view and from the stack. -/
  apart : ∀ q ∈ F ++ [(r 2 - BitVec.ofNat 64 n, n)], Apart q (r 12, 48)
  /-- It has no coin. -/
  empty : SpentAt (r 12) m

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {B : CoinBase p H} {n : Nat}
  {r : Nat → Word} {coins : UtxoSet} {F : List (Word × Nat)} {o : OutPoint} {m m₀ : Memory}
  {post : State → Prop}

/-- What the caller's object at `a` holds after the call. The view has the ranges `F'` then. -/
def GotCoin (p : Permissions) (H : Heap (Data p)) (a : Word) (found : Option Coin)
    (F F' : List (Word × Nat)) (answer : Word) (m heap : Memory) : Prop :=
  match found with
  | none => answer = 0#64 ∧ (readLE heap (a + 36#64) 4).toNat ≤ 28 ∧ Spread H m F F'
  | some coin => answer ≠ 0#64 ∧ ∃ d, TempCoin p H a coin d heap ∧
      Spread H m F (F' ++ coinBlock d coin) ∧ ∀ b ∈ coinBlock d coin, ∀ f ∈ F', Apart f b

/-- The result of `GetCoin`: the view stands for the same set. -/
def GetBack (B : CoinBase p H) (n : Nat) (r : Nat → Word) (coins : UtxoSet)
    (F : List (Word × Nat)) (o : OutPoint) (m : Memory) : State → Prop :=
  Handed H ⟨B.code, r, m⟩ (F ++ [(r 2 - BitVec.ofNat 64 n, n), (r 12, 48)]) fun q heap =>
    Through H (B.room (r 10)) F [(r 2 - BitVec.ofNat 64 n, n), (r 12, 48)] B.cost m heap ∧
      ∃ F', B.holds (r 10) coins F' heap ∧
        GotCoin p H (r 12) (coins.lookup o) F F' (q 10) m heap

/-- From the memory `m₀` on, the machine code of `GetCoin` with `n` bytes of stack gives the coins
of the views. -/
def GetsCoins (B : CoinBase p H) (n : Nat) (lib : Library) (m₀ : Memory) : Prop :=
  ∀ {r coins F o m}, Frozen p m₀ m → GetSite B n r coins F o m →
    Leads p lib ⟨B.code, r, m⟩ (GetBack B n r coins F o m)

/-- It does so from any later memory on. -/
theorem GetsCoins.frozen (h : GetsCoins B n lib m₀) (same : Frozen p m₀ m) :
    GetsCoins B n lib m := fun later => h (same.trans later)

/-- A call of `GetCoin` and the rest of its caller. -/
theorem leads_get (get : GetsCoins B n lib m₀) (later : Frozen p m₀ m)
    (site : GetSite B n r coins F o m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (k : ∀ q heap F', q 2 = r 2 → Keeps CoreSha.saved q r → Frozen p m heap →
      Through H (B.room (r 10)) F [(r 2 - BitVec.ofNat 64 n, n), (r 12, 48)] B.cost m heap →
      B.holds (r 10) coins F' heap →
      GotCoin p H (r 12) (coins.lookup o) F F' (q 10) m heap →
      Leads p lib ⟨r 1, q, heap⟩ post) : Leads p lib ⟨B.code, r, m⟩ post := by
  refine leads_handed (get later site) keep fun q heap top kept _ back same => ?_
  obtain ⟨step, F', view, got⟩ := back
  exact k q heap F' top kept same step view got

end BtcLean.Impl.ISA.RV64.Chain
