import BtcLean.Impl.ISA.X86.Chain.Go.Ready

/-!
  # Further functions of the Go runtime that btcd's decoders call on x86-64

  The proofs about the decoders assume these contracts. The code of the
  functions is not part of the checked images.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Fresh)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.X86.Go Wide

/-- The functions that only the decoders use. -/
structure DecodeLibrary (G : Program) : Prop where
  /-- `convTstring` stores the address at RAX and the length at RBX in a new object.
  The empty string is not allowed here, because it has a shared object. -/
  convTstring : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word),
    Ready G S r m [(r 4 + 8#64, 16)] [] G.deep G.fee → r 3 ≠ 0#64 →
    Leads G.p G.lib ⟨0x485ea0#64, r, f, m, fs⟩
      (Returned G ⟨0x485ea0#64, r, f, m, fs⟩ [(r 4 + 8#64, 16)] G.fee fun q heap =>
        Fresh G.base m heap [] (q 0, 16) ∧ Owned (reads G.p) (writes G.p) 8 (q 0, 16) ∧
          readLE heap (q 0) 8 = r 0 ∧ readLE heap (q 0 + 8#64) 8 = r 3)
  /-- `fmt.Sprintf` can print a witness flag. The format is a string constant of the binary, and
  RCX points to one argument of the type `[1]wire.TxFlag`. Nothing is said about the text. -/
  sprintfFlag : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (p : Word),
    Ready G S r m [(r 4 + 8#64, 40)] [(r 1, 16), (p, 1)] G.deep G.fee →
    0x977000 ≤ (r 0).toNat ∧ (r 0).toNat + (r 3).toNat ≤ 0xb29c39 ∧ (r 3).toNat ≤ 4096 →
    r 7 = 1#64 → r 6 = 1#64 → Shown (reads G.p) 8 (r 1, 16) →
    readLE m (r 1) 8 = 0x9d3e00#64 → readLE m (r 1 + 8#64) 8 = p →
    Shown (reads G.p) 1 (p, 1) →
    Leads G.p G.lib ⟨0x4f2660#64, r, f, m, fs⟩
      (Returned G ⟨0x4f2660#64, r, f, m, fs⟩ [(r 4 + 8#64, 40)] G.fee fun q heap =>
        (q 3).toNat ≤ 2 ^ 16 ∧ Fresh G.base m heap [] (q 0, (q 3).toNat) ∧
          Owned (reads G.p) (writes G.p) 1 (q 0, (q 3).toNat))

end BtcLean.Impl.ISA.X86.BtcdDecode
