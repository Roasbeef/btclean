import BtcLean.Impl.ISA.X86.Chain.Go.Message
import BtcLean.Impl.ISA.X86.Chain.Go.Ready
import BtcLean.Impl.ISA.X86.Chain.Go.Returned

/-!
  # The functions of btcd and of the Go runtime that the merkle root needs on x86-64

  Each field is the theorem that a proof of the machine code of the function
  would give. The addresses are those of the linked binary.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Fresh)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The hash functions and the growth of a slice. -/
structure MessageLibrary (G : Program) : Prop where
  /-- `DoubleHashRaw` calls the closure at RAX and hashes the message twice. The
  result lies on the stack. -/
  doubleHash : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (l : List (Word × Nat)) (bytes : List UInt8),
    Ready G S r m [(r 4 + 8#64, 40)] l G.deep G.fee → Message G S m l (r 0) bytes →
    Leads G.p G.lib ⟨0x753d60#64, r, f, m, fs⟩
      (Returned G ⟨0x753d60#64, r, f, m, fs⟩ [(r 4 + 8#64, 40)] G.fee fun _ heap =>
        Symbolic.Bytes heap (r 4 + 8#64) (Sha256.sha256d bytes))
  /-- `DoubleHashH` hashes the slice in RAX, RBX and RCX twice. -/
  doubleHashSlice : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (bytes : List UInt8),
    Ready G S r m [(r 4 + 8#64, 56)] [(r 0, bytes.length)] G.deep G.fee →
    r 3 = BitVec.ofNat 64 bytes.length → bytes.length < 2 ^ 32 →
    Shown (reads G.p) 1 (r 0, bytes.length) → Symbolic.Bytes m (r 0) bytes →
    Leads G.p G.lib ⟨0x753ca0#64, r, f, m, fs⟩
      (Returned G ⟨0x753ca0#64, r, f, m, fs⟩ [(r 4 + 8#64, 56)] G.fee fun _ heap =>
        Symbolic.Bytes heap (r 4 + 8#64) (Sha256.sha256d bytes))
  /-- `growslice` moves a slice to a new array. RAX points to the old array, RBX
  has the new length, RCX the old capacity and RDI the number of new elements.
  The type of the elements is at RSI. The result has the new array, the new length
  and the new capacity. -/
  growSlice : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (n old num cap al : Nat),
    Ready G S r m [(r 4 + 8#64, 40)] [(r 0, n * old)] G.deep (G.fee + 4 * (n * (old + num))) →
    Within S.I (r 6, 48) → readLE S.start (r 6) 8 = BitVec.ofNat 64 n →
    r 3 = BitVec.ofNat 64 (old + num) → r 1 = BitVec.ofNat 64 cap →
    r 7 = BitVec.ofNat 64 num → cap < old + num → old ≤ cap → old + num < 2 ^ 24 →
    0 < n → n < 2 ^ 8 → n % al = 0 → 8 % al = 0 → Shown (reads G.p) al (r 0, n * old) →
    Leads G.p G.lib ⟨0x48b260#64, r, f, m, fs⟩
      (Returned G ⟨0x48b260#64, r, f, m, fs⟩ [(r 4 + 8#64, 40)] (G.fee + 4 * (n * (old + num)))
        fun q heap => ∃ cap', old + num ≤ cap' ∧ cap' ≤ 3 * (old + num) + 8 ∧
          q 3 = BitVec.ofNat 64 (old + num) ∧ q 1 = BitVec.ofNat 64 cap' ∧
          Fresh G.base m heap [] (q 0, n * cap') ∧
          Owned (reads G.p) (writes G.p) al (q 0, n * cap') ∧
          Copy m heap (q 0) (r 0) (n * old))

end BtcLean.Impl.ISA.X86.Go
