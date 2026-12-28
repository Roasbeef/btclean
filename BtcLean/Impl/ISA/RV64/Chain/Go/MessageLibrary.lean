import BtcLean.Impl.ISA.RV64.Chain.Go.Message
import BtcLean.Impl.ISA.RV64.Chain.Go.Ready

/-!
  # The functions of btcd and of the Go runtime that the merkle root needs

  Each field is the theorem that a proof of the machine code of the function
  would give. The addresses are those of the linked binary.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The hash functions and the growth of a slice. -/
structure MessageLibrary (G : Program) : Prop where
  /-- `DoubleHashRaw` calls the closure at X10 and hashes the message twice. The
  result lies on the stack. -/
  doubleHash : ∀ (S : Given) (r : Nat → Word) (m : Memory) (l : List (Word × Nat))
    (bytes : List UInt8),
    Ready G S r m [(r 2 + 8#64, 40)] l G.deep G.fee → Message G S m l (r 10) bytes →
    Leads G.p G.lib ⟨0x29b8e0#64, r, m⟩
      (Returned G ⟨0x29b8e0#64, r, m⟩ [(r 2 + 8#64, 40)] G.fee fun _ heap =>
        Symbolic.Bytes heap (r 2 + 8#64) (Sha256.sha256d bytes))
  /-- `DoubleHashH` hashes the slice in X10, X11 and X12 twice. -/
  doubleHashSlice : ∀ (S : Given) (r : Nat → Word) (m : Memory) (bytes : List UInt8),
    Ready G S r m [(r 2 + 8#64, 56)] [(r 10, bytes.length)] G.deep G.fee →
    r 11 = BitVec.ofNat 64 bytes.length → bytes.length < 2 ^ 32 →
    Shown G.p.readable 1 (r 10, bytes.length) → Symbolic.Bytes m (r 10) bytes →
    Leads G.p G.lib ⟨0x29b778#64, r, m⟩
      (Returned G ⟨0x29b778#64, r, m⟩ [(r 2 + 8#64, 56)] G.fee fun _ heap =>
        Symbolic.Bytes heap (r 2 + 8#64) (Sha256.sha256d bytes))
  /-- `growslice` moves a slice to a new array. X10 points to the old array, X11
  has the new length, X12 the old capacity and X13 the number of new elements.
  The type of the elements is at X14. The result has the new array, the new length
  and the new capacity. -/
  growSlice : ∀ (S : Given) (r : Nat → Word) (m : Memory) (n old num cap al : Nat),
    Ready G S r m [(r 2 + 8#64, 40)] [(r 10, n * old)] G.deep (G.fee + 4 * (n * (old + num))) →
    Within S.I (r 14, 48) → readLE S.start (r 14) 8 = BitVec.ofNat 64 n →
    r 11 = BitVec.ofNat 64 (old + num) → r 12 = BitVec.ofNat 64 cap →
    r 13 = BitVec.ofNat 64 num → cap < old + num → old ≤ cap → old + num < 2 ^ 24 →
    0 < n → n < 2 ^ 8 → n % al = 0 → 8 % al = 0 → Shown G.p.readable al (r 10, n * old) →
    Leads G.p G.lib ⟨0x7e410#64, r, m⟩
      (Returned G ⟨0x7e410#64, r, m⟩ [(r 2 + 8#64, 40)] (G.fee + 4 * (n * (old + num)))
        fun q heap => ∃ cap', old + num ≤ cap' ∧ cap' ≤ 3 * (old + num) + 8 ∧
          q 11 = BitVec.ofNat 64 (old + num) ∧ q 12 = BitVec.ofNat 64 cap' ∧
          Fresh G m heap [] (q 10, n * cap') ∧
          Owned G.p.readable G.p.writable al (q 10, n * cap') ∧
          Copy m heap (q 10) (r 10) (n * old))

end BtcLean.Impl.ISA.RV64.Go
