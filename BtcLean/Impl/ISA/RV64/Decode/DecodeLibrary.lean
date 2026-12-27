import BtcLean.Impl.ISA.RV64.Chain.Go.Ready

/-!
  # Further functions of the Go runtime that btcd's decoders call

  The proofs about the decoders assume these contracts. The code of the
  functions is not part of the checked images.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The functions that only the decoders use. -/
structure DecodeLibrary (G : Program) : Prop where
  /-- `convTstring` stores the address and the length of a string in a new object.
  The empty string is not allowed here, because it has a shared object. -/
  convTstring : ∀ (S : Given) (r : Nat → Word) (m : Memory),
    Ready G S r m [(r 2 + 8#64, 16)] [] G.deep G.fee → r 11 ≠ 0#64 →
    Leads G.p G.lib ⟨0x7a100#64, r, m⟩
      (Returned G ⟨0x7a100#64, r, m⟩ [(r 2 + 8#64, 16)] G.fee fun q heap =>
        Fresh G m heap [] (q 10, 16) ∧ Owned G.p.readable G.p.writable 8 (q 10, 16) ∧
          readLE heap (q 10) 8 = r 10 ∧ readLE heap (q 10 + 8#64) 8 = r 11)
  /-- `fmt.Sprintf` can print a witness flag. The format is a string constant of the binary, and
  X12 points to one argument of the type `[1]wire.TxFlag`. Nothing is said about the text. -/
  sprintfFlag : ∀ (S : Given) (r : Nat → Word) (m : Memory) (p : Word),
    Ready G S r m [(r 2 + 8#64, 40)] [(r 12, 16), (p, 1)] G.deep G.fee →
    0x450000 ≤ (r 10).toNat ∧ (r 10).toNat + (r 11).toNat ≤ 0x5f95e1 ∧ (r 11).toNat ≤ 4096 →
    r 13 = 1#64 → r 14 = 1#64 → Shown G.p.readable 8 (r 12, 16) →
    readLE m (r 12) 8 = 0x4acb00#64 → readLE m (r 12 + 8#64) 8 = p →
    Shown G.p.readable 1 (p, 1) →
    Leads G.p G.lib ⟨0xcc9c8#64, r, m⟩
      (Returned G ⟨0xcc9c8#64, r, m⟩ [(r 2 + 8#64, 40)] G.fee fun q heap =>
        (q 11).toNat ≤ 2 ^ 16 ∧ Fresh G m heap [] (q 10, (q 11).toNat) ∧
          Owned G.p.readable G.p.writable 1 (q 10, (q 11).toNat))

end BtcLean.Impl.ISA.RV64.Decode
