import BtcLean.Impl.ISA.RV64.Chain.Go.TreeAt
import BtcLean.Impl.ISA.RV64.Chain.HeaderTree
import BtcLean.Impl.ISA.X86.Chain.BtcdAcceptErrors
import BtcLean.Impl.ISA.X86.Chain.BtcdHeaderContext
import BtcLean.Impl.ISA.X86.Chain.BtcdHeaderSanity
import BtcLean.Impl.ISA.X86.Chain.Go.ClockAt
import BtcLean.Impl.ISA.X86.Chain.Go.LowBits

/-!
  # The checks of a header in maybeAcceptBlockHeader of btcd on x86-64

  Checked claims:
  * `leads_acceptChecks`: the function calls CheckBlockHeaderSanity and
    CheckBlockHeaderContext. It returns their errors. Otherwise it goes on.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain (ContextVerdict HeaderTree SanityVerdict)
open BtcLean.Impl.ISA.RV64.Go
  (Given NetworkAt TreeAt VersionsAt errorSize flagWord hashKey)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open Wide Go

variable {G : Program} {S : Given} {u q : Nat → Word} {m heap : Memory} {g g₀ : Flags}
  {i v p a w₁ w₂ c t o j fs : Word} {f : List (BitVec 8) → Word}
  {T : Hash256 → List BlockHeader} {cost e : Nat} {h : BlockHeader}
  {out : (Nat → Word) → Memory → Prop} {fast skip : Bool}
  {P : HeaderChainParams} {times : Nat → Prop} {good : Nat → Hash256 → Bool}
  {last : Option Nat → Prop}

private theorem low_and {x y : Word} (low : 0xffffffff#64 &&& y = y) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (x &&& 0xffffffff#64)) &&& y = x &&& y := by
  have small : (x &&& 0xffffffff#64).toNat < 2 ^ 32 := by
    rw [BitVec.toNat_and]
    exact Nat.and_lt_two_pow _ (by decide)
  have same : BitVec.setWidth 64 (BitVec.setWidth 32 (x &&& 0xffffffff#64)) =
      x &&& 0xffffffff#64 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    omega
  rw [same, BitVec.and_assoc, low]

private theorem byte_again (x : Word) :
    BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 8 (x &&& 0xff#64))) =
      BitVec.setWidth 8 x := by
  rw [← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and]
  rw [show (0xff#64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

set_option maxRecDepth 65536 in
/-- The fourth stretch of the function checks the header. -/
theorem leads_acceptChecks (rt : Runtime G) (big : BigLibrary G) (math : BigArithmetic G)
    (sort : SortLibrary G) (hashes : HashLibrary G)
    (work : Linked G.p BtcdWorkAMD64.image heap)
    (code : Linked G.p BtcdHeaderAMD64.image heap)
    (context : Linked G.p BtcdContextAMD64.image heap)
    (points : Linked G.p BtcdCheckpointAMD64.image heap)
    (time : Linked G.p BtcdTimeAMD64.image heap) (parts : Linked G.p BtcdAcceptAMD64.image heap)
    (types : BtcdTypes S) (logs : LogTypes S) (tables : BtcdTables G S) (globals : BtcdGlobals G S)
    (logger : Logger G S 0xfc67d0#64 t o j)
    (ready : Ready G S u m (acceptWrites u i v) [] (G.deep + 816 + 256) cost)
    (spill : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 24))
    (head : HeaderAt G S (u 3) h) (net : NetworkAt G.base S (u 0) P.pow)
    (versions : VersionsAt S (readLE S.start (u 0 + 48#64) 8) P.version)
    (clock : ClockAt G S (u 0) c times) (checks : Checkpoints G S (u 0) w₁ w₂ good last)
    (at_ : TreeAt G.base S f T) (tree : HeaderTree P T) (positive : 0 < P.pow.powLimit)
    (bounds : P.pow.RetargetArithmeticBounded) (flags : u 1 &&& 1#64 = flagWord fast)
    (flag' : BitVec.setWidth 8 (u 7) = if skip then 1#8 else 0#8)
    (st : AcceptState G S u m i v (f (hashKey h.prevBlockHash)) a cost e q heap)
    (known : T h.prevBlockHash ≠ [])
    (word : readLE heap (u 0 + 240#64) 8 = w₁) (word' : readLE heap (u 0 + 248#64) 8 = w₂)
    (cheap : 62 * G.fee + 1264 ≤ e)
    (sanity : ∀ q heap c, SanityVerdict P.pow.powLimit h (u 1 &&& 2#64 == 0#64) times (some c) →
      Refused G m (some c) q heap → out q heap)
    (broken : ∀ q heap c, ContextVerdict P fast skip (.onTop (T h.prevBlockHash) h)
      (good (T h.prevBlockHash).length h.hash) last (some c) →
      Refused G m (some c) q heap → out q heap) :
    Leads G.p G.lib ⟨0x7a47f9#64, q, g, heap, fs⟩
      (AcceptPhase G S u g₀ m fs i v (f (hashKey h.prevBlockHash)) cost (e - 12 * G.fee -
        (50 * G.fee + 1264)) out 0x7a4872#64 fun a' _ => a' = a ∧
          SanityVerdict P.pow.powLimit h (u 1 &&& 2#64 == 0#64) times none ∧
          ContextVerdict P fast skip (.onTop (T h.prevBlockHash) h)
            (good (T h.prevBlockHash).length h.hash) last none) := by
  obtain ⟨mid, now, ⟨chain, header, flagSlot, skipSlot, previous, parent, node⟩, free, free'⟩ := st
  obtain ⟨clockOwn, clockTable, clockObject, clock⟩ := clock
  have shown : Shown (reads G.p) _ _ := net.shown
  have field := net.field
  have table : Shown (reads G.p) _ _ := net.params.shown
  have table' := net.params.own
  obtain ⟨d, len, cap, limit⟩ := net.params.limit
  generalize ptr : readLE S.start (u 0 + 48#64) 8 = params at *
  delta acceptWrites at now ready
  xgo_resume 248
  xgo_run
  xgo_call leads_headerSanity (h := h) (p := c) (limit := P.pow.powLimit) rt big hashes clock work
    code time types tables globals with q₁ heap ⟨e₁, verdict, type, fresh, error, code₁, nil⟩
  have two : BitVec.setWidth 64 (BitVec.setWidth 32 (u 1 &&& 0xffffffff#64)) &&& 2#64 =
      u 1 &&& 2#64 := low_and (by decide)
  have one : BitVec.setWidth 64 (BitVec.setWidth 32 (u 1 &&& 0xffffffff#64)) &&& 1#64 =
      u 1 &&& 1#64 := low_and (by decide)
  rw [two] at verdict
  cases e₁ with
  | some c₁ =>
    simp only [errorSize, reduceCtorEq, ite_false] at type fresh error now skirts
    refine Leads.mono ?_ fun _ => Or.inl
    xgo_run
    xgo_return
    refine ⟨still, ?_, ?_, sanity _ _ c₁ verdict (refused rfl rfl (made _ (.head _)) error ?_)⟩
    · simp only [readMemory]
    · simp only [readMemory]
    · exact code₁ c₁ rfl
  | none =>
    simp only [ite_true] at type
    clear fresh error code₁ nil
    replace now := now.less (w' := [(u 4 + 18446744073709551360#64, 256), (u 4 + 8#64, 24),
      (u 0 + 240#64, 16), (i + 40#64, 4), (v, 4)]) (l' := [(u 4 + 18446744073709551360#64, 256),
      (u 4, 8), (u 4 + 8#64, 24), (u 0 + 240#64, 16), (i + 40#64, 4), (v, 4)]) (n' := [])
      (by region) (by region) (by region) le_rfl le_rfl
    replace skirts := now.skirts
    have chain := at_.chain h.prevBlockHash
    have valid := tree.bits h.prevBlockHash
    have fixed := fun same => tree.fixed same h.prevBlockHash
    obtain ⟨h', l, eq⟩ := List.exists_cons_of_ne_nil known
    rw [eq] at chain valid fixed broken ⊢
    xgo_run
    xgo_call leads_headerContext (h := h) (h' := h') (l := l) (P := P) (fast := fast) (skip := skip)
      (good := good) (last := last) (w₁ := w₁) (w₂ := w₂) rt big math sort hashes work code
      context points time types logs tables globals logger with q₂ heap
      ⟨e₂, verdict', type, fresh, error, code₂, nil⟩
    · exact ⟨chain, (ite_eq_right (List.cons_ne_nil _ _)).symm⟩
    · rw [one, flags]
    · rw [byte_again, flag']
    cases e₂ with
    | some c₂ =>
      simp only [errorSize, reduceCtorEq, ite_false] at type fresh error now skirts
      refine Leads.mono ?_ fun _ => Or.inl
      xgo_run
      xgo_return
      refine ⟨still, ?_, ?_, broken _ _ c₂ verdict' (refused rfl rfl (made _ (.head _)) error ?_)⟩
      · simp only [readMemory]
      · simp only [readMemory]
      · exact code₂ c₂ rfl
    | none =>
      simp only [ite_true] at type
      clear fresh error code₂ nil
      xgo_run 466
      refine .done (.inr ⟨rfl, rfl, _, ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, rfl,
        verdict, verdict'⟩)
      all_goals dsimp only
      · xgo_midway
      · go_state
      all_goals first
        | with_reducible assumption
        | simp only [readMemory]

end BtcLean.Impl.ISA.X86.Chain
