import BtcLean.Impl.ISA.RV64.Chain.Go.Printable

/-!
  # The logger of a btcd package

  Each package of btcd has a variable `log` with an interface value. The program
  sets it before it handles any block. The header checks call one of its methods,
  `Debugf`. Whether the logger prints the text or drops it, the method returns.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- A logger can print the value at `p` with the type at `t`. This is so for
every value that `Sprintf` can print. A `time.Duration` has a method that
gives its text. -/
def Loggable (G : Program) (m : Memory) (l : List (Word × Nat)) (p t : Word) : Prop :=
  Printable G m l p t ∨
    t = 0x546b20#64 ∧ Shown G.p.readable 8 (p, 8) ∧ Covered [(p, 8)] l

/-- The variable at `v` has a logger. Its methods are at `t`, its object is at
`o`, and `Debugf` starts at `f`. -/
structure Logger (G : Program) (S : Given) (v t o f : Word) : Prop where
  /-- The variable can be read. -/
  shown : Shown G.p.readable 8 (v, 16)
  /-- No function changes it. -/
  own : Within S.I (v, 16)
  /-- The table. -/
  table : readLE S.start v 8 = t
  /-- The object. -/
  object : readLE S.start (v + 8#64) 8 = o
  /-- The table has the address of the method. -/
  shown' : Shown G.p.readable 8 (t + 48#64, 8)
  /-- No function changes it. -/
  own' : Within S.I (t + 48#64, 8)
  /-- The address. -/
  method : readLE S.start (t + 48#64) 8 = f
  /-- It is even. -/
  even : f.toNat % 2 = 0
  /-- `Debugf` returns. The format is a string constant of the binary, and X13
  points to `k` arguments. -/
  debugf : ∀ (S : Given) (r : Nat → Word) (m : Memory) (l : List (Word × Nat)) (k : Nat),
    Ready G S r m [(r 2 + 8#64, 48)] ((r 13, 16 * k) :: l) G.deep G.fee → r 10 = o →
    0x450000 ≤ (r 11).toNat ∧ (r 11).toNat + (r 12).toNat ≤ 0x5f95e1 ∧ (r 12).toNat ≤ 4096 →
    r 14 = BitVec.ofNat 64 k → r 15 = BitVec.ofNat 64 k → k ≤ 8 →
    Shown G.p.readable 8 (r 13, 16 * k) →
    (∀ i < k, Loggable G m l (readLE m (r 13 + BitVec.ofNat 64 (16 * i + 8)) 8)
      (readLE m (r 13 + BitVec.ofNat 64 (16 * i)) 8)) →
    Leads G.p G.lib ⟨f, r, m⟩ (Returned G ⟨f, r, m⟩ [(r 2 + 8#64, 48)] G.fee fun _ _ => True)

end BtcLean.Impl.ISA.RV64.Go
