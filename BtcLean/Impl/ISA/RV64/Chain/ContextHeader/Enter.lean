import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.Busy
import BtcLean.Impl.ISA.RV64.Chain.GetNextWork

/-!
  # The check of the difficulty bits in Core on RV64

  `ContextualCheckBlockHeader` first asks for the target that the header must
  carry.

  Checked claims:
  * `leads_bits`: the function goes on exactly if the header has these bits.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P : HeaderChainParams}
  {cell a : Word} {x last : BlockHeader} {rest : Branch} {m heap : Memory} {r u : Nat → Word}

set_option maxRecDepth 65536 in
/-- The first check. -/
theorem leads_bits (host : Host p lib cell m) (code : HeaderCode p m)
    (site : Site p H P a x last rest r m) :
    Leads p lib ⟨coreRV64ContextualCheckBlockHeaderBase, r, m⟩ fun t =>
      P.pow.getNextWorkRequired rest.length (last :: rest.headers) x.time = some x.bits ∧
          Midway p lib H P cell a x last rest r m 120#64 t ∨
        P.pow.getNextWorkRequired rest.length (last :: rest.headers) x.time ≠ some x.bits ∧
          Midway p lib H P cell a x last rest r m 408#64 t := by
  have ⟨link, stack, taken, header, manager, branch, small, _, _, _⟩ := site
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨⟨shown1, fixed1⟩, ⟨shown2, fixed2⟩, chain, plain, params⟩ := manager
  have pow := params.pow
  have ⟨⟨shown3, fixed3⟩, _, _, _, time, bits, _⟩ := header
  have ⟨shown4, fixed4⟩ := branch.1.links
  have height := branch.1.height
  have live := host.live (a := r 14) (by region)
  have later : Later p m m := .refl
  have code' := code.header .contextualCheckBlockHeader
  rv_run code'
  refine leads_branch (fun none => absurd none live) fun _ => ?_
  rv_run code'
  rv_call leads_getNextWork host code.header code.uint (params := P.pow) (last := last)
    (rest := rest) (newTime := x.time)
    (time := by simp only [↓readPut]; exact header.time) with q heap changes ⟨want, value, q10⟩
  have code' := code.header .contextualCheckBlockHeader
  rv_run code' 408 114
  have changed : Changes [(r 2 - 17248#64, 17248)] m heap := by region
  have site := site.since (.changes changed (by simpa using taken)) later
  have number : readLE heap (r 2 - 844#64) 4 = BitVec.ofNat 64 (rest.length + 1) := by
    rv_fact
    rw [narrow_ofNat, signed_small (by omega), count_up small,
      BitVec.ushiftRight_zero, narrow_ofNat, wide_small (by omega)]
  have busy : Busy p lib cell a (rest.length + 1) r q heap := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, number⟩
    · constructor <;> rv_fact
    all_goals rv_fact
  refine leads_branch (fun same => ?_) fun other => ?_
  · have same : x.bits = want := UInt32.toBitVec_inj.mp ((signed_same _ _).mp same)
    rv_run code' 120
    exact .done (.inl ⟨by rw [value, same], rfl, busy.keeps (by dsimp only; rv_keeps), site,
      changed, later⟩)
  · refine .done (.inr ⟨fun yes => other ?_, rfl, busy.keeps (by dsimp only; rv_keeps), site,
      changed, later⟩)
    rw [value, Option.some.injEq] at yes
    rw [yes]

end BtcLean.Impl.ISA.RV64.Chain.ContextHeader
