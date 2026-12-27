import BtcLean.Impl.ISA.X86.Chain.ContextHeader.Busy
import BtcLean.Impl.ISA.X86.Chain.GetNextWork

/-!
  # The check of the difficulty bits in Core on x86-64

  `ContextualCheckBlockHeader` first asks for the target that the header must
  carry.

  Checked claims:
  * `leads_bits`: the function goes on exactly if the header has these bits.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (Branch)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P : HeaderChainParams}
  {fs a : Word} {x last : BlockHeader} {rest : Branch} {m heap : Memory} {r u : Nat → Word}
  {f : Flags}

/-- The next height in a register of 32 bits. -/
theorem count_up {n : Nat} (small : n + 1 < 2 ^ 31) :
    ((BitVec.ofNat 64 n).setWidth 32 + 1#32).setWidth 64 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 65536 in
/-- The first check. -/
theorem leads_bits (host : Host p lib fs) (code : HeaderCode p m)
    (site : Site p H P a x last rest r m) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockHeaderBase, r, f, m, fs⟩ fun t =>
      P.pow.getNextWorkRequired rest.length (last :: rest.headers) x.time = some x.bits ∧
          Midway p fs H P a x last rest r m 132#64 t ∨
        P.pow.getNextWorkRequired rest.length (last :: rest.headers) x.time ≠ some x.bits ∧
          Midway p fs H P a x last rest r m 576#64 t := by
  have ⟨link, df, top, stack, taken, header, manager, branch, small, _, _, ones, _, _⟩ := site
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨link1, link2, chain, plain, params⟩ := manager
  have ⟨shown1, fixed1⟩ := link1.user
  have ⟨shown2, fixed2⟩ := link2.user
  have pow := params.pow
  have ⟨object, _, _, _, time, bits, _⟩ := header
  have ⟨shown3, fixed3⟩ := object.user
  have ⟨shown4, fixed4⟩ := branch.1.links.user
  have height := branch.1.height
  have live := host.live (a := r 8) (by region)
  have later : Frozen (user p) m m := .refl
  have code' := code.header .contextualCheckBlockHeader
  x_run code'
  refine leads_branch (fun none => absurd none live) fun _ => ?_
  x_run code'
  x_call leads_getNextWork host code.header code.uint ones (params := P.pow) (last := last)
    (rest := rest) (newTime := x.time)
    (time := by simp only [↓readPut]; exact header.time) with q heap changes ⟨want, value, q0⟩
  have code' := code.header .contextualCheckBlockHeader
  x_run code' 576 117
  have changed : Changes [(r 4 - 17208#64, 17208)] m heap := by region
  have site := site.since changed later
  have number : readLE heap (r 4 - 764#64) 4 = BitVec.ofNat 64 (rest.length + 1) := by
    x_fact
    rw [BitVec.ushiftRight_zero, narrow_wide, count_up small]
  have busy : Busy p fs a (rest.length + 1) r m q heap := by
    refine ⟨?_, ?_, ?_, ?_, ?_, number, ?_⟩
    · constructor <;> x_fact
    all_goals x_fact
  refine leads_branch (fun same => ?_) fun other => ?_
  · have same : x.bits = want := UInt32.toBitVec_inj.mp same
    x_run code' 132
    exact .done (.inl ⟨by rw [value, same], rfl, rfl, busy, site, changed, later⟩)
  · refine .done (.inr ⟨fun yes => other ?_, rfl, rfl, busy, site, changed, later⟩)
    rw [value, Option.some.injEq] at yes
    rw [yes]

end BtcLean.Impl.ISA.X86.Chain.ContextHeader
