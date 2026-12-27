import BtcLean.Impl.ISA.X86.Chain.Go.Runtime

/-!
  # The messages of the errors about coins

  The functions of btcd that check and connect the transactions of a block print outpoints
  and amounts in their errors. The error of a lost coin is a string of its own type.

  Each field of `ErrorLibrary` is the theorem that a proof of the machine code of the function
  would give. The addresses are those of the linked binary.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Fresh Given Held Unseen)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- `Sprintf` can print the value at `p` with the type at `t`, also if it is an outpoint or an
amount. The memory of the value lies in the ranges `l`. -/
inductive CoinPrintable (G : Program) (m : Memory) (l : List (Word × Nat)) (p : Word) :
    Word → Prop
  /-- A value of the other types. -/
  | plain {t : Word} (h : Printable G m l p t) : CoinPrintable G m l p t
  /-- An outpoint. Its method `String` writes the hash and the index. -/
  | outPoint (shown : Shown (reads G.p) 4 (p, 36)) (use : Covered [(p, 36)] l) :
    CoinPrintable G m l p 0xa42e20#64
  /-- An amount. Its method `String` writes it in bitcoins. -/
  | amount (shown : Shown (reads G.p) 8 (p, 8)) (use : Covered [(p, 8)] l) :
    CoinPrintable G m l p 0xa305a0#64

/-- The functions for these messages. -/
structure ErrorLibrary (G : Program) : Prop where
  /-- `fmt.Sprintf` returns a new string. The format is a string constant of the binary, and
  RCX points to `k` arguments. Nothing is said about the text. -/
  sprintf : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word)
    (l : List (Word × Nat)) (k : Nat),
    Ready G S r m [(r 4 + 8#64, 40)] ((r 1, 16 * k) :: l) G.deep G.fee →
    0x977000 ≤ (r 0).toNat ∧ (r 0).toNat + (r 3).toNat ≤ 0xb29c39 ∧ (r 3).toNat ≤ 4096 →
    r 7 = BitVec.ofNat 64 k → r 6 = BitVec.ofNat 64 k → k ≤ 8 →
    Shown (reads G.p) 8 (r 1, 16 * k) →
    (∀ i < k, CoinPrintable G m l (readLE m (r 1 + BitVec.ofNat 64 (16 * i + 8)) 8)
      (readLE m (r 1 + BitVec.ofNat 64 (16 * i)) 8)) →
    Leads G.p G.lib ⟨0x4f2660#64, r, g, m, fs⟩
      (Returned G ⟨0x4f2660#64, r, g, m, fs⟩ [(r 4 + 8#64, 40)] G.fee fun q heap =>
        (q 3).toNat ≤ 2 ^ 16 ∧ Fresh G.base m heap [] (q 0, (q 3).toNat) ∧
          Owned (reads G.p) (writes G.p) 1 (q 0, (q 3).toNat))
  /-- `convTstring` stores the address and the length of a string. For the empty string it
  returns a shared zero value. -/
  convString : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word),
    Ready G S r m [(r 4 + 8#64, 16)] [] G.deep G.fee →
    Leads G.p G.lib ⟨0x485ea0#64, r, g, m, fs⟩
      (Returned G ⟨0x485ea0#64, r, g, m, fs⟩ [(r 4 + 8#64, 16)] G.fee fun q heap =>
        q 0 ≠ 0#64 ∧ Held G.base (r 4) heap (q 0, 16) ∧ Unseen G.base m (q 0, 16) ∧
          Shown (reads G.p) 8 (q 0, 16) ∧ readLE heap (q 0 + 8#64) 8 = r 3 ∧
          (r 3 ≠ 0#64 → readLE heap (q 0) 8 = r 0))

end BtcLean.Impl.ISA.X86.Go
