import BtcLean.Impl.ISA.X86.Chain.Hasher
import BtcLean.Serialize.CompactSize

/-!
  # The compact size of a script on x86-64

  `WriteCompactSize` stays outside the proof. It gives the hasher the compact
  size of RSI.

  Checked claims:
  * `leads_hasherCount`: the compact size comes after the message.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open Core.Sha (Buffered)
open CoreSha (Service Entry)
open Wide

variable {p : Permissions} {lib : Library} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
  {bytes : List UInt8}

/-- `WriteCompactSize` gives the hasher the compact size of RSI. -/
theorem leads_hasherCount (cover : lib.Covers (CoreSha.library p))
    (code : Linked p hasherImage m) (site : HasherSite p r m) (prior : Buffered m (r 7) bytes)
    {n : Nat} (size : r 6 = BitVec.ofNat 64 n)
    (small : bytes.length + (CompactSize.encode (UInt64.ofNat n)).length < 2 ^ 64) :
    Leads p lib ⟨Service.count.base, r, f, m, fs⟩
      (Returned saved ⟨Service.count.base, r, f, m, fs⟩
        [(r 4 - 4096#64, 4096), (r 7, 104)] fun _ heap =>
          Buffered heap (r 7) (bytes ++ CompactSize.encode (UInt64.ofNat n))) := by
  obtain ⟨link, df, stack, top, object, gap⟩ := site
  have entry : Entry p ⟨Service.count.base, r, f, m, fs⟩ .count := by
    have aligned := stack.aligned
    have low : Owned (reads p) (writes p) 1 (r 4 - 4096#64, 4096) := by region
    refine ⟨rfl, code .count, ?_, ⟨top.read, link⟩, df, ⟨low.read, low.write⟩, object.read,
      object.write, gap.reads⟩
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at aligned ⊢
    omega
  obtain ⟨ready, live, allowed⟩ := cover ⟨Service.count.base, r, f, m, fs⟩
    ⟨.count, entry, trivial⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, all⟩ := allowed t reply
  obtain ⟨changes, absorbed⟩ := all .count rfl
  have same : UInt64.ofBitVec (r 6) = UInt64.ofNat n := by rw [size]; rfl
  refine .of back changes ?_
  rw [← same] at small ⊢
  exact absorbed bytes prior small

end BtcLean.Impl.ISA.X86.Chain
