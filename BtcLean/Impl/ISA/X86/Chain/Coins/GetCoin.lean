import BtcLean.Impl.ISA.RV64.Chain.Coins.GetCoin
import BtcLean.Impl.ISA.X86.Chain.Objects
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
# What the virtual function `GetCoin` does on x86-64

The function receives the view, an outpoint and a coin object without a coin. It fills the object
and returns true in AL if the view has a coin for the outpoint. Otherwise it returns false, and
the object has no block.

Checked claims:

* `leads_get`: a call of the function and the rest of its caller.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CoinBase GotCoin OutPointAt SpentAt Through)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- A call of `GetCoin` for the outpoint `o` with `n` bytes of stack. -/
structure GetSite {p : Permissions} {H : Heap (UserData p)} (B : CoinBase (user p) H) (n : Nat)
    (r : Nat → Word) (coins : UtxoSet) (F : List (Word × Nat)) (o : OutPoint)
    (m : Memory) : Prop where
  /-- The return address is canonical. -/
  link : Canonical (Btcd.RiscV.readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - BitVec.ofNat 64 n, n)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack and the return address are in use. -/
  stackTaken : H.Owned m (r 4 - BitVec.ofNat 64 n) (n + 8)
  /-- They are apart from the view. -/
  off : ∀ f ∈ F, Apart f (r 4 - BitVec.ofNat 64 n, n + 8)
  /-- The view. -/
  view : B.holds (r 7) coins F m
  /-- There is room for one coin. -/
  room : ∃ k, B.room (r 7) m (k + B.cost)
  /-- The outpoint. -/
  point : OutPointAt (user p) (r 6) o m
  /-- The call does not change the outpoint. -/
  still : Fixed (writes p) (r 6, 36) ∨ H.Owned m (r 6) 36 ∧
    ∀ q ∈ F ++ [(r 4 - BitVec.ofNat 64 n, n + 8), (r 2, 48)], Apart q (r 6, 36)
  /-- The program may use the caller's object. -/
  object : Owned (reads p) (writes p) 8 (r 2, 48)
  /-- The object is in use. -/
  objectTaken : H.Owned m (r 2) 48
  /-- It is apart from the view and from the stack. -/
  apart : ∀ q ∈ F ++ [(r 4 - BitVec.ofNat 64 n, n + 8)], Apart q (r 2, 48)
  /-- It has no coin. -/
  empty : SpentAt (r 2) m

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {B : CoinBase (user p) H}
  {n : Nat} {fs : Word} {r : Nat → Word} {f : Flags} {coins : UtxoSet} {F : List (Word × Nat)}
  {o : OutPoint} {m m₀ : Memory} {post : State → Prop}

/-- The result of `GetCoin`: the view stands for the same set, and AL tells whether the object
has a coin. -/
def GetBack (B : CoinBase (user p) H) (n : Nat) (r : Nat → Word) (f : Flags) (fs : Word)
    (coins : UtxoSet) (F : List (Word × Nat)) (o : OutPoint) (m : Memory) : State → Prop :=
  Handed H ⟨B.code, r, f, m, fs⟩ (F ++ [(r 4 - BitVec.ofNat 64 n, n), (r 2, 48)]) fun q heap =>
    Through H (B.room (r 7)) F [(r 4 - BitVec.ofNat 64 n, n), (r 2, 48)] B.cost m heap ∧
      ∃ F', B.holds (r 7) coins F' heap ∧
        GotCoin (user p) H (r 2) (coins.lookup o) F F' (((q 0).setWidth 8).setWidth 64) m heap

/-- From the memory `m₀` on, the machine code of `GetCoin` with `n` bytes of stack gives the coins
of the views. -/
def GetsCoins (B : CoinBase (user p) H) (n : Nat) (lib : Library) (fs : Word) (m₀ : Memory) :
    Prop :=
  ∀ {r f coins F o m}, Frozen (user p) m₀ m → GetSite B n r coins F o m →
    Leads p lib ⟨B.code, r, f, m, fs⟩ (GetBack B n r f fs coins F o m)

/-- It does so from any later memory on. -/
theorem GetsCoins.frozen (h : GetsCoins B n lib fs m₀) (same : Frozen (user p) m₀ m) :
    GetsCoins B n lib fs m := fun later => h (same.trans later)

/-- A call of `GetCoin` and the rest of its caller. -/
theorem leads_get (get : GetsCoins B n lib fs m₀) (later : Frozen (user p) m₀ m)
    (site : GetSite B n r coins F o m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (k : ∀ q g heap F', q 4 = r 4 + 8#64 → Keeps saved q r → Forward q →
      Frozen (user p) m heap →
      Through H (B.room (r 7)) F [(r 4 - BitVec.ofNat 64 n, n), (r 2, 48)] B.cost m heap →
      B.holds (r 7) coins F' heap →
      GotCoin (user p) H (r 2) (coins.lookup o) F F' (((q 0).setWidth 8).setWidth 64) m heap →
      Leads p lib ⟨Btcd.RiscV.readLE m (r 4) 8, q, g, heap, fs⟩ post) :
    Leads p lib ⟨B.code, r, f, m, fs⟩ post := by
  refine leads_handed (get later site) keep fun q g heap top kept df _ back same => ?_
  obtain ⟨step, F', view, got⟩ := back
  exact k q g heap F' top kept df same step view got

end BtcLean.Impl.ISA.X86.Chain
