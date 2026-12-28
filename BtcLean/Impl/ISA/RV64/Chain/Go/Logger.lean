import BtcLean.Impl.ISA.RV64.Chain.Go.Printable

/-!
  # The logger of a btcd package

  Each package of btcd has a variable `log` with an interface value. The program
  sets it before it handles any block. The checks call its methods `Debugf` and
  `Infof`. Whether the logger prints the text or drops it, the method returns.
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
    t = 0x558020#64 ∧ Shown G.p.readable 8 (p, 8) ∧ Covered [(p, 8)] l

/-- The variable at `v` has a logger. Its methods are at `t`, and its object is
at `o`. The method at the offset `k` starts at `f`. -/
structure LogMethod (G : Program) (S : Given) (v k t o f : Word) : Prop where
  /-- The variable can be read. -/
  shown : Shown G.p.readable 8 (v, 16)
  /-- No function changes it. -/
  own : Within S.I (v, 16)
  /-- The table. -/
  table : readLE S.start v 8 = t
  /-- The object. -/
  object : readLE S.start (v + 8#64) 8 = o
  /-- The table has the address of the method. -/
  shown' : Shown G.p.readable 8 (t + k, 8)
  /-- No function changes it. -/
  own' : Within S.I (t + k, 8)
  /-- The address. -/
  method : readLE S.start (t + k) 8 = f
  /-- It is even. -/
  even : f.toNat % 2 = 0
  /-- The method returns. The format is a string constant of the binary, and X13
  points to `n` arguments. -/
  call : ∀ (S : Given) (r : Nat → Word) (m : Memory) (l : List (Word × Nat)) (n : Nat),
    Ready G S r m [(r 2 + 8#64, 48)] ((r 13, 16 * n) :: l) G.deep G.fee → r 10 = o →
    0x450000 ≤ (r 11).toNat ∧ (r 11).toNat + (r 12).toNat ≤ 0x60b8a1 ∧ (r 12).toNat ≤ 4096 →
    r 14 = BitVec.ofNat 64 n → r 15 = BitVec.ofNat 64 n → n ≤ 8 →
    Shown G.p.readable 8 (r 13, 16 * n) →
    (∀ i < n, Loggable G m l (readLE m (r 13 + BitVec.ofNat 64 (16 * i + 8)) 8)
      (readLE m (r 13 + BitVec.ofNat 64 (16 * i)) 8)) →
    Leads G.p G.lib ⟨f, r, m⟩ (Returned G ⟨f, r, m⟩ [(r 2 + 8#64, 48)] G.fee fun _ _ => True)

/-- The variable at `v` has a logger, and its method `Debugf` starts at `f`. -/
abbrev Logger (G : Program) (S : Given) (v t o f : Word) : Prop := LogMethod G S v 48#64 t o f

/-- The method `Infof` of the logger starts at `f`. -/
abbrev InfoLogger (G : Program) (S : Given) (v t o f : Word) : Prop :=
  LogMethod G S v 80#64 t o f

end BtcLean.Impl.ISA.RV64.Go
