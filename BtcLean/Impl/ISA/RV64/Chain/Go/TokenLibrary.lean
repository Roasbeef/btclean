import BtcLean.Impl.ISA.RV64.Chain.Go.Runtime

/-!
  # The functions of the Go runtime that a script tokenizer needs

  Each field is the theorem that a proof of the machine code of the function
  would give. The addresses are those of the linked binary.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The address and the length of a string constant of the binary. -/
def Named (p n : Word) : Prop :=
  0x450000 ≤ p.toNat ∧ p.toNat + n.toNat ≤ 0x60b8a1 ∧ n.toNat ≤ 4096

/-- One more entry of the write barrier, and the function that joins strings. -/
structure TokenLibrary (G : Program) : Prop where
  /-- `gcWriteBarrier3` returns room for three pointers. -/
  barrier3 : Barrier G 0x81e38#64 24
  /-- `concatstring4` joins four strings to a new one. They are string constants of the binary,
  and at least two of them are not empty. Nothing is said about the text. -/
  concat4 : ∀ (S : Given) (r : Nat → Word) (m : Memory),
    Ready G S r m [(r 2 + 8#64, 72)] [] G.deep G.fee → r 10 = 0#64 → Named (r 11) (r 12) →
    Named (r 13) (r 14) → Named (r 15) (r 16) → Named (r 17) (r 8) → r 12 ≠ 0#64 →
    r 16 ≠ 0#64 →
    Leads G.p G.lib ⟨0x68150#64, r, m⟩
      (Returned G ⟨0x68150#64, r, m⟩ [(r 2 + 8#64, 72)] G.fee fun q heap =>
        (q 11).toNat ≤ 2 ^ 16 ∧ Fresh G m heap [] (q 10, (q 11).toNat) ∧
          Owned G.p.readable G.p.writable 1 (q 10, (q 11).toNat))

end BtcLean.Impl.ISA.RV64.Go
