import BtcLean.Impl.ISA.X86.Chain.Go.Runtime

/-!
  # The function of the Go runtime that a script tokenizer needs on x86-64

  The field is the theorem that a proof of the machine code of the function would
  give. The address is that of the linked binary.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Given Fresh)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The address and the length of a string constant of the binary. -/
def Named (p n : Word) : Prop :=
  0x977000 ≤ p.toNat ∧ p.toNat + n.toNat ≤ 0xb29c39 ∧ n.toNat ≤ 4096

/-- The function that joins strings. -/
structure TokenLibrary (G : Program) : Prop where
  /-- `concatstring4` joins four strings to a new one. They are string constants of the
  binary, and at least two of them are not empty. Nothing is said about the text. -/
  concat4 : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word),
    Ready G S r m [(r 4 + 8#64, 72)] [] G.deep G.fee → r 0 = 0#64 → Named (r 3) (r 1) →
    Named (r 7) (r 6) → Named (r 8) (r 9) → Named (r 10) (r 11) → r 1 ≠ 0#64 →
    r 9 ≠ 0#64 →
    Leads G.p G.lib ⟨0x46dbc0#64, r, f, m, fs⟩
      (Returned G ⟨0x46dbc0#64, r, f, m, fs⟩ [(r 4 + 8#64, 72)] G.fee fun q heap =>
        (q 3).toNat ≤ 2 ^ 16 ∧ Fresh G.base m heap [] (q 0, (q 3).toNat) ∧
          Owned (reads G.p) (writes G.p) 1 (q 0, (q 3).toNat))

end BtcLean.Impl.ISA.X86.Go
