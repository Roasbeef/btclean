import BtcLean.Impl.ISA.RV64.WideCall
import BtcLean.Impl.ISA.RV64.Reflect.Run
import BtcLean.Impl.ISA.LibraryCovers
import BtcLean.Impl.ISA.Symbolic.Copies

/-!
  # The library functions behind Core's hash functions on RV64

  The hash functions call `memcpy` of the C library and the two byte swaps of
  libgcc. These functions are not part of the executable, so their contracts
  stay assumptions. `memcpy` may use 1 KiB below the stack pointer. A byte swap
  works in registers.

  Checked claims:
  * Every admitted call has a reply.
  * `leads_copy`: a call of `memcpy` returns with the bytes of the source at
    the destination.
  * `leads_swap4`, `leads_swap8`: a call of a byte swap returns with the bytes of
    A0 reversed.
  * `reverses`: `__bswapsi2` reverses the bytes of a 32-bit word.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory State put DisjointRead)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Reflect (reverse reverse8)
open BtcLean.Impl.ISA.RV64.Reflect (Reverses)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (Back)
open Wide

/-- The three library functions. -/
inductive Helper where
  /-- `memcpy`. -/
  | copy
  /-- `__bswapsi2`, for 32-bit words. -/
  | swap4
  /-- `__bswapdi2`, for 64-bit words. -/
  | swap8
  deriving DecidableEq

/-- The linked entry of each function. -/
def Helper.base : Helper → Word
  | .copy => 0x60d60
  | .swap4 => 0x60220
  | .swap8 => 0x60c40

/-- What the caller establishes. A copy goes from A1 to A0 and has A2 bytes. -/
def Helper.needs (p : Permissions) (s : State) : Helper → Prop
  | .copy => Owned p.readable p.writable 16 (s.regs 2 - 1024, 1024) ∧
      Span p.readable (s.regs 11) (s.regs 12).toNat ∧
      Span p.writable (s.regs 10) (s.regs 12).toNat ∧
      Apart (s.regs 2 - 1024, 1024) (s.regs 11, (s.regs 12).toNat) ∧
      Apart (s.regs 2 - 1024, 1024) (s.regs 10, (s.regs 12).toNat) ∧
      Apart (s.regs 10, (s.regs 12).toNat) (s.regs 11, (s.regs 12).toNat)
  | .swap4 => s.regs 10 = ((s.regs 10).truncate 32).signExtend 64
  | .swap8 => True

/-- What each function does. -/
def Helper.effect (s t : State) : Helper → Prop
  | .copy => Changes [(s.regs 10, (s.regs 12).toNat), (s.regs 2 - 1024, 1024)] s.mem t.mem ∧
      Copy s.mem t.mem (s.regs 10) (s.regs 11) (s.regs 12).toNat ∧ t.regs 10 = s.regs 10
  | .swap4 => t.mem = s.mem ∧ t.regs 10 = (reverse ((s.regs 10).truncate 32)).signExtend 64
  | .swap8 => t.mem = s.mem ∧ t.regs 10 = reverse8 (s.regs 10)

/-- The contract of the three functions, selected by the program counter. -/
def helpers (p : Permissions) : Library where
  ready s := (s.regs 1).toNat % 2 = 0 ∧ ∃ k : Helper, s.pc = k.base ∧ k.needs p s
  reply s t := Back s t ∧ ∀ k : Helper, s.pc = k.base → k.effect s t

/-- The entry address identifies the function. -/
theorem Helper.base_inj {a b : Helper} (h : a.base = b.base) : a = b := by
  revert h
  cases a <;> cases b <;> decide

variable {p : Permissions} {lib : Library} {s : State} {m : Memory} {r : Nat → Word} {n al be : Nat}

/-- Every admitted call has a reply. -/
theorem helpers_live (h : (helpers p).ready s) : ∃ t, (helpers p).reply s t := by
  obtain ⟨_, k, at_, _⟩ := h
  have one (a : Word) (heap : Memory) (ok : k.effect s ⟨s.regs 1, put s.regs 10 a, heap⟩) :
      (helpers p).reply s ⟨s.regs 1, put s.regs 10 a, heap⟩ := by
    refine ⟨⟨rfl, rfl, fun j mem => ?_⟩, fun j pc => ?_⟩
    · simp only [CoreSha.saved, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> rfl
    · obtain rfl := Helper.base_inj (at_.symm.trans pc)
      exact ok
  cases k with
  | copy =>
    let heap : Memory := fun x => if (x - s.regs 10).toNat < (s.regs 12).toNat then
      s.mem (s.regs 11 + (x - s.regs 10)) else s.mem x
    refine ⟨_, one (s.regs 10) heap ⟨fun x out => ?_, fun i lt => ?_, rfl⟩⟩
    · exact ite_eq_right (Nat.not_lt.mpr (out _ (.head _)))
    · have dist : s.regs 10 + BitVec.ofNat 64 i - s.regs 10 = BitVec.ofNat 64 i := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]
      have small : (BitVec.ofNat 64 i).toNat < (s.regs 12).toNat := by
        have := (s.regs 12).isLt
        rw [BitVec.toNat_ofNat]
        omega
      change (if _ then _ else _) = _
      rw [dist, ite_eq_left small]
  | swap4 => exact ⟨_, one _ s.mem ⟨rfl, rfl⟩⟩
  | swap8 => exact ⟨_, one _ s.mem ⟨rfl, rfl⟩⟩

/-- A call of `memcpy`. -/
theorem leads_copy (cover : lib.Covers (helpers p)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 1024#64, 1024)) (size : r 12 = BitVec.ofNat 64 n)
    (small : n < 2 ^ 64) (src : Shown p.readable al (r 11, n))
    (dst : Owned p.readable p.writable be (r 10, n)) (one : Apart (r 2 - 1024#64, 1024) (r 11, n))
    (two : Apart (r 2 - 1024#64, 1024) (r 10, n)) (gap : Apart (r 10, n) (r 11, n)) :
    Leads p lib ⟨396640#64, r, m⟩ (Returned ⟨396640#64, r, m⟩ [(r 10, n), (r 2 - 1024#64, 1024)]
      fun q heap => q 10 = r 10 ∧ Copy m heap (r 10) (r 11) n) := by
  have count : (r 12).toNat = n := by rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  obtain ⟨ready, live, allowed⟩ := cover ⟨396640#64, r, m⟩ ⟨link, .copy, rfl, by
    simp only [Helper.needs, count]
    exact ⟨stack, src.read, dst.write, one, two, gap⟩⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, effect⟩ := allowed t reply
  obtain ⟨changes, bytes, result⟩ := effect .copy rfl
  simp only [count] at changes bytes
  exact ⟨back, changes, result, bytes⟩

/-- A call of `__bswapdi2`. -/
theorem leads_swap8 (cover : lib.Covers (helpers p)) (link : (r 1).toNat % 2 = 0) :
    Leads p lib ⟨396352#64, r, m⟩ (Returned ⟨396352#64, r, m⟩ [] fun q heap =>
      q 10 = reverse8 (r 10) ∧ heap = m) := by
  obtain ⟨ready, live, allowed⟩ := cover ⟨396352#64, r, m⟩ ⟨link, .swap8, rfl, trivial⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, effect⟩ := allowed t reply
  obtain ⟨same, result⟩ := effect .swap8 rfl
  exact ⟨back, fun x _ => congrFun same x, result, same⟩

/-- A call of `__bswapsi2`. -/
theorem leads_swap4 {w : BitVec 32} (cover : lib.Covers (helpers p)) (link : (r 1).toNat % 2 = 0)
    (arg : r 10 = w.signExtend 64) :
    Leads p lib ⟨393760#64, r, m⟩ (Returned ⟨393760#64, r, m⟩ [] fun q heap =>
      q 10 = (reverse w).signExtend 64 ∧ heap = m) := by
  have low : (r 10).truncate 32 = w := by
    rw [arg]
    bv_decide
  obtain ⟨ready, live, allowed⟩ := cover ⟨393760#64, r, m⟩ ⟨link, .swap4, rfl, by
    change r 10 = ((r 10).truncate 32).signExtend 64
    rw [low, arg]⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, effect⟩ := allowed t reply
  obtain ⟨same, result⟩ := effect .swap4 rfl
  exact ⟨back, fun x _ => congrFun same x, result.trans (by rw [low]), same⟩

/-- `__bswapsi2` is the byte swap that the block functions need. -/
theorem reverses (cover : lib.Covers (helpers p)) (q : Permissions) :
    Reverses q lib 0x60220 := by
  intro u at_ link arg
  obtain ⟨ready, live, allowed⟩ := cover u ⟨link, .swap4, at_, arg⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, effect⟩ := allowed t reply
  obtain ⟨same, result⟩ := effect .swap4 at_
  refine ⟨back.pc, fun i mem => ?_, result, same⟩
  simp only [Reflect.saved, List.mem_cons] at mem
  rcases mem with rfl | mem
  · exact back.top
  · exact back.kept i (by simpa only [CoreSha.saved, List.mem_cons] using mem)

end BtcLean.Impl.ISA.RV64.CoreSha256
