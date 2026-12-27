import BtcLean.Impl.ISA.RV64.Chain.Go.Runtime

/-!
  # The messages of the errors about coins

  The functions of btcd that check and connect the transactions of a block print outpoints
  and amounts in their errors. The error of a lost coin is a string of its own type.

  Each field of `ErrorLibrary` is the theorem that a proof of the machine code of the function
  would give. The addresses are those of the linked binary.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- `Sprintf` can print the value at `p` with the type at `t`, also if it is an outpoint or an
amount. The memory of the value lies in the ranges `l`. -/
inductive CoinPrintable (G : Program) (m : Memory) (l : List (Word × Nat)) (p : Word) :
    Word → Prop
  /-- A value of the other types. -/
  | plain {t : Word} (h : Printable G m l p t) : CoinPrintable G m l p t
  /-- An outpoint. Its method `String` writes the hash and the index. -/
  | outPoint (shown : Shown G.p.readable 4 (p, 36)) (use : Covered [(p, 36)] l) :
    CoinPrintable G m l p 0x51b7e0#64
  /-- An amount. Its method `String` writes it in bitcoins. -/
  | amount (shown : Shown G.p.readable 8 (p, 8)) (use : Covered [(p, 8)] l) :
    CoinPrintable G m l p 0x508ec0#64

/-- The functions for these messages. -/
structure ErrorLibrary (G : Program) : Prop where
  /-- `fmt.Sprintf` returns a new string. The format is a string constant of the binary, and
  X12 points to `k` arguments. Nothing is said about the text. -/
  sprintf : ∀ (S : Given) (r : Nat → Word) (m : Memory) (l : List (Word × Nat)) (k : Nat),
    Ready G S r m [(r 2 + 8#64, 40)] ((r 12, 16 * k) :: l) G.deep G.fee →
    0x450000 ≤ (r 10).toNat ∧ (r 10).toNat + (r 11).toNat ≤ 0x5f95e1 ∧ (r 11).toNat ≤ 4096 →
    r 13 = BitVec.ofNat 64 k → r 14 = BitVec.ofNat 64 k → k ≤ 8 →
    Shown G.p.readable 8 (r 12, 16 * k) →
    (∀ i < k, CoinPrintable G m l (readLE m (r 12 + BitVec.ofNat 64 (16 * i + 8)) 8)
      (readLE m (r 12 + BitVec.ofNat 64 (16 * i)) 8)) →
    Leads G.p G.lib ⟨0xcc9c8#64, r, m⟩
      (Returned G ⟨0xcc9c8#64, r, m⟩ [(r 2 + 8#64, 40)] G.fee fun q heap =>
        (q 11).toNat ≤ 2 ^ 16 ∧ Fresh G m heap [] (q 10, (q 11).toNat) ∧
          Owned G.p.readable G.p.writable 1 (q 10, (q 11).toNat))
  /-- `convTstring` stores the address and the length of a string. For the empty string it
  returns a shared zero value. -/
  convString : ∀ (S : Given) (r : Nat → Word) (m : Memory),
    Ready G S r m [(r 2 + 8#64, 16)] [] G.deep G.fee →
    Leads G.p G.lib ⟨0x7a100#64, r, m⟩
      (Returned G ⟨0x7a100#64, r, m⟩ [(r 2 + 8#64, 16)] G.fee fun q heap =>
        q 10 ≠ 0#64 ∧ Held G (r 2) heap (q 10, 16) ∧ Unseen G m (q 10, 16) ∧
          Shown G.p.readable 8 (q 10, 16) ∧ readLE heap (q 10 + 8#64) 8 = r 11 ∧
          (r 11 ≠ 0#64 → readLE heap (q 10) 8 = r 10))

end BtcLean.Impl.ISA.RV64.Go
