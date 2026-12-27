import BtcLean.Impl.ISA.CoreThrowImages
import BtcLean.Impl.ISA.LibraryCovers
import BtcLean.Impl.ISA.Symbolic.Copies
import BtcLean.Impl.ISA.Symbolic.Solve
import BtcLean.Impl.ISA.X86.SysVEntry
import BtcLean.Impl.ISA.X86.Wide.Call

/-!
  # The library function behind Core's hash functions on x86-64

  The hash functions call `memcpy` of the C library. It is not part of the
  executable, so its contract stays an assumption. `memcpy` may use 1 KiB below
  the return address.

  Checked claims:
  * Every admitted call has a reply.
  * `leads_copy`: a call returns with the bytes of the source at the
    destination.
-/

namespace BtcLean.Impl.ISA.X86.CoreSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.EvalImages (coreAMD64MemcpyPLTBase)
open BtcLean.Impl.ISA.Symbolic
open CoreSha (Back)
open Wide

/-- The ranges that a copy may change: the destination and 1 KiB of stack. -/
def copyWrites (s : State) : List (Word × Nat) :=
  [(s.regs 7, (s.regs 2).toNat), (s.regs 4 - 1024#64, 1024)]

/-- The contract of `memcpy`. A copy goes from RSI to RDI and has RDX bytes. -/
def helpers (p : Permissions) : Library where
  ready s := s.pc = coreAMD64MemcpyPLTBase ∧ SysVEntry p 1024 s ∧
    Span (reads p) (s.regs 6) (s.regs 2).toNat ∧ Span (writes p) (s.regs 7) (s.regs 2).toNat ∧
    Apart (s.regs 4 - 1024#64, 1032) (s.regs 6, (s.regs 2).toNat) ∧
    Apart (s.regs 4 - 1024#64, 1032) (s.regs 7, (s.regs 2).toNat) ∧
    Apart (s.regs 7, (s.regs 2).toNat) (s.regs 6, (s.regs 2).toNat)
  reply s t := Back s t ∧ Changes (copyWrites s) s.mem t.mem ∧
    Copy s.mem t.mem (s.regs 7) (s.regs 6) (s.regs 2).toNat ∧ t.regs 0 = s.regs 7

/-- Every call has a reply. -/
theorem helpers_live (p : Permissions) (s : State) : ∃ t, (helpers p).reply s t := by
  refine ⟨⟨readLE s.mem (s.regs 4) 8, fun j => if j = 4 then s.regs 4 + 8 else
    if j = 0 then s.regs 7 else if j = dfSlot then 0 else s.regs j, s.flags,
    fun x => if (x - s.regs 7).toNat < (s.regs 2).toNat then
      s.mem (s.regs 6 + (x - s.regs 7)) else s.mem x, s.fsBase⟩, ⟨rfl, rfl, ?_, rfl, ?_⟩, ?_, ?_,
    rfl⟩
  · intro j mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp [State.directionFlag, dfSlot]
  · exact fun x out => ite_eq_right (Nat.not_lt.mpr (out _ (.head _)))
  · intro i lt
    have dist : s.regs 7 + BitVec.ofNat 64 i - s.regs 7 = BitVec.ofNat 64 i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    have small : (BitVec.ofNat 64 i).toNat < (s.regs 2).toNat := by
      have := (s.regs 2).isLt
      rw [BitVec.toNat_ofNat]
      omega
    change (if _ then _ else _) = _
    rw [dist, ite_eq_left small]

variable {p : Permissions} {lib : Library} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
  {n al be : Nat}

/-- A call of `memcpy`. -/
theorem leads_copy (cover : lib.Covers (helpers p)) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 1032#64, 1032))
    (top : Shown (reads p) 8 (r 4, 8)) (size : r 2 = BitVec.ofNat 64 n) (small : n < 2 ^ 64)
    (src : Shown (reads p) al (r 6, n)) (dst : Owned (reads p) (writes p) be (r 7, n))
    (one : Apart (r 4 - 1024#64, 1032) (r 6, n)) (two : Apart (r 4 - 1024#64, 1032) (r 7, n))
    (gap : Apart (r 7, n) (r 6, n)) :
    Leads p lib ⟨366864#64, r, f, m, fs⟩ (Returned saved ⟨366864#64, r, f, m, fs⟩
      [(r 7, n), (r 4 - 1024#64, 1024)] fun q heap => q 0 = r 7 ∧ Copy m heap (r 7) (r 6) n) := by
  have count : (r 2).toNat = n := by rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have aligned := stack.aligned
  have low : Owned (reads p) (writes p) 1 (r 4 - 1024#64, 1024) := by region
  obtain ⟨ready, live, allowed⟩ := cover ⟨366864#64, r, f, m, fs⟩ ⟨rfl, ⟨by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at aligned ⊢
      omega, ⟨top.read, link⟩, df, low.read, low.write⟩, by
    simp only [count]
    exact ⟨src.read, dst.write, one, two, gap⟩⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, changes, bytes, result⟩ := allowed t reply
  simp only [copyWrites, count] at changes bytes
  exact .of back changes ⟨result, bytes⟩

end BtcLean.Impl.ISA.X86.CoreSha256
