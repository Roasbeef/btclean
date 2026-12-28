import BtcLean.Impl.ISA.X86.Chain.Go.Printable
import BtcLean.Impl.ISA.X86.Chain.Go.Ready
import BtcLean.Impl.ISA.X86.Chain.Go.Returned

/-!
  # The logger of a btcd package

  Each package of btcd has a variable `log` with an interface value. The program
  sets it before it handles any block. The checks call its methods `Debugf` and
  `Infof`. Whether the logger prints the text or drops it, the method returns.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- A logger can print the value at `p` with the type at `t`. This is so for
every value that `Sprintf` can print. A `time.Duration` has a method that
gives its text. -/
def Loggable (G : Program) (m : Memory) (l : List (Word × Nat)) (p t : Word) : Prop :=
  Printable G m l p t ∨
    t = 0xa7b820#64 ∧ Shown (reads G.p) 8 (p, 8) ∧ Covered [(p, 8)] l

/-- The variable at `v` has a logger. Its methods are at `t`, and its object is
at `o`. The method at the offset `k` starts at `f`. -/
structure LogMethod (G : Program) (S : Given) (v k t o f : Word) : Prop where
  /-- The variable can be read. -/
  shown : Shown (reads G.p) 8 (v, 16)
  /-- No function changes it. -/
  own : Within S.I (v, 16)
  /-- The table. -/
  table : readLE S.start v 8 = t
  /-- The object. -/
  object : readLE S.start (v + 8#64) 8 = o
  /-- The table has the address of the method. -/
  shown' : Shown (reads G.p) 8 (t + k, 8)
  /-- No function changes it. -/
  own' : Within S.I (t + k, 8)
  /-- The address. -/
  method : readLE S.start (t + k) 8 = f
  /-- It is a canonical address. -/
  canonical : Canonical f
  /-- The method returns. The format is a string constant of the binary, and RDI
  points to `n` arguments. -/
  call : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word) (l : List (Word × Nat))
    (n : Nat),
    Ready G S r m [(r 4 + 8#64, 48)] ((r 7, 16 * n) :: l) G.deep G.fee → r 0 = o →
    0x977000 ≤ (r 3).toNat ∧ (r 3).toNat + (r 1).toNat ≤ 0xb385b9 ∧ (r 1).toNat ≤ 4096 →
    r 6 = BitVec.ofNat 64 n → r 8 = BitVec.ofNat 64 n → n ≤ 8 →
    Shown (reads G.p) 8 (r 7, 16 * n) →
    (∀ i < n, Loggable G m l (readLE m (r 7 + BitVec.ofNat 64 (16 * i + 8)) 8)
      (readLE m (r 7 + BitVec.ofNat 64 (16 * i)) 8)) →
    Leads G.p G.lib ⟨f, r, g, m, fs⟩
      (Returned G ⟨f, r, g, m, fs⟩ [(r 4 + 8#64, 48)] G.fee fun _ _ => True)

/-- The variable at `v` has a logger, and its method `Debugf` starts at `f`. -/
abbrev Logger (G : Program) (S : Given) (v t o f : Word) : Prop := LogMethod G S v 48#64 t o f

/-- The method `Infof` of the logger starts at `f`. -/
abbrev InfoLogger (G : Program) (S : Given) (v t o f : Word) : Prop :=
  LogMethod G S v 80#64 t o f

end BtcLean.Impl.ISA.X86.Go
