import BtcLean.Impl.ISA.RV64.Chain.AcceptParts
import BtcLean.Impl.ISA.RV64.Chain.AcceptPhase
import BtcLean.Impl.ISA.RV64.Chain.BtcdAcceptErrors
import BtcLean.Impl.ISA.RV64.Chain.BtcdHeaderContext
import BtcLean.Impl.ISA.RV64.Chain.BtcdHeaderSanity
import BtcLean.Impl.ISA.RV64.Chain.Go.ClockAt
import BtcLean.Impl.ISA.RV64.Chain.Go.TreeAt
import BtcLean.Impl.ISA.RV64.Chain.HeaderTree

/-!
  # The checks of a header in maybeAcceptBlockHeader of btcd on RV64

  Checked claims:
  * `leads_acceptChecks`: the function calls CheckBlockHeaderSanity and
    CheckBlockHeaderContext. It returns their errors. Otherwise it goes on.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open Wide Go

variable {G : Program} {S : Given} {u q : Nat → Word} {m heap : Memory}
  {i v p a w₁ w₂ c t o g : Word} {f : List (BitVec 8) → Word} {T : Hash256 → List BlockHeader}
  {cost e : Nat} {h : BlockHeader} {out : (Nat → Word) → Memory → Prop} {fast skip : Bool}
  {P : HeaderChainParams} {times : Nat → Prop} {good : Nat → Hash256 → Bool}
  {last : Option Nat → Prop}

private theorem low_and {x y : Word} (low : 0xffffffff#64 &&& y = y) :
    x &&& 0xffffffff#64 &&& y = x &&& y := by
  rw [BitVec.and_assoc, low]

set_option maxRecDepth 65536 in
/-- The fourth stretch of the function checks the header. -/
theorem leads_acceptChecks (rt : Runtime G) (big : BigLibrary G) (math : BigArithmetic G)
    (sort : SortLibrary G) (hashes : HashLibrary G)
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (work : Linked G.p BtcdWorkRV64.image heap)
    (code : Linked G.p BtcdHeaderRV64.image heap)
    (context : Linked G.p BtcdContextRV64.image heap)
    (points : Linked G.p BtcdCheckpointRV64.image heap)
    (time : Linked G.p BtcdTimeRV64.image heap) (parts : Linked G.p AcceptPart.image heap)
    (types : BtcdTypes S) (logs : LogTypes S) (tables : BtcdTables G S) (globals : BtcdGlobals G S)
    (logger : Logger G S 0xa87720#64 t o g) (site : AcceptFrame G u i v)
    (head : HeaderAt G S (u 11) h) (net : NetworkAt G S (u 10) P.pow)
    (versions : VersionsAt S (readLE S.start (u 10 + 48#64) 8) P.version)
    (clock : ClockAt G S (u 10) c times) (checks : Checkpoints G S (u 10) w₁ w₂ good last)
    (at_ : TreeAt G S f T) (tree : HeaderTree P T) (positive : 0 < P.pow.powLimit)
    (bounds : P.pow.RetargetArithmeticBounded) (flags : u 12 &&& 1#64 = flagWord fast)
    (flag' : u 13 &&& 0xff#64 = flagWord skip)
    (st : AcceptState G S u m i v (f (hashKey h.prevBlockHash)) a cost e q heap)
    (known : T h.prevBlockHash ≠ [])
    (word : readLE heap (u 10 + 240#64) 8 = w₁) (word' : readLE heap (u 10 + 248#64) 8 = w₂)
    (cheap : 62 * G.fee + 1264 ≤ e)
    (sanity : ∀ q heap c, SanityVerdict P.pow.powLimit h (u 12 &&& 2#64 == 0#64) times (some c) →
      Refused G m (some c) q heap → out q heap)
    (broken : ∀ q heap c, ContextVerdict P fast skip (.onTop (T h.prevBlockHash) h)
      (good (T h.prevBlockHash).length h.hash) last (some c) →
      Refused G m (some c) q heap → out q heap) :
    Leads G.p G.lib ⟨0x2dc45c#64, q, heap⟩
      (AcceptPhase G S u m i v (f (hashKey h.prevBlockHash)) cost (e - 12 * G.fee -
        (50 * G.fee + 1264)) out 0x2dc4a2#64 fun a' _ => a' = a ∧
          SanityVerdict P.pow.powLimit h (u 12 &&& 2#64 == 0#64) times none ∧
          ContextVerdict P fast skip (.onTop (T h.prevBlockHash) h)
            (good (T h.prevBlockHash).length h.hash) last none) := by
  obtain ⟨now, top, thread, ⟨back, chain, header, flagSlot, skipSlot, previous, parent, node⟩, free,
    free'⟩ := st
  obtain ⟨link, thread', frame, spill, away, away₁, away₂, away₃⟩ := site
  obtain ⟨clockOwn, clockTable, clockObject, clock⟩ := clock
  have shown := net.shown
  have field := net.field
  have table := net.params.shown
  have table' := net.params.own
  obtain ⟨d, len, cap, limit⟩ := net.params.limit
  generalize ptr : readLE S.start (u 10 + 48#64) 8 = params at *
  delta acceptWrites at now away
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_call leads_headerSanity (h := h) (p := c) (limit := P.pow.powLimit) rt big hashes clock jumps
    work code time types tables globals with q₁ heap ⟨e₁, verdict, type, fresh, error, code₁, nil⟩
  have two : u 12 &&& 0xffffffff#64 &&& 2#64 = u 12 &&& 2#64 := low_and (by decide)
  have one : u 12 &&& 0xffffffff#64 &&& 1#64 = u 12 &&& 1#64 := low_and (by decide)
  rw [two] at verdict
  cases e₁ with
  | some c₁ =>
    simp only [errorSize, reduceCtorEq, ite_false] at type fresh error now skirts
    refine Leads.mono ?_ fun _ => Or.inl
    go_run
    go_run
    go_return
    refine ⟨still, ?_, ?_, sanity _ _ c₁ verdict (refused rfl rfl (made _ (.head _)) error ?_)⟩
    · simp only [readMemory]
    · simp only [readMemory]
    · exact code₁ c₁ rfl
  | none =>
    simp only [ite_true] at type
    clear fresh error code₁ nil
    replace now := now.less (w' := [(u 2 + 18446744073709551368#64, 248), (u 2 + 8#64, 24),
      (u 10 + 240#64, 16), (i + 40#64, 4), (v, 4)]) (l' := [(u 2 + 18446744073709551368#64, 248),
      (u 2 + 8#64, 24), (u 10 + 240#64, 16), (i + 40#64, 4), (v, 4)]) (n' := []) (by region)
      (by region) (by region) le_rfl le_rfl
    replace skirts := now.skirts
    have chain := at_.chain h.prevBlockHash
    have valid := tree.bits h.prevBlockHash
    have fixed := fun same => tree.fixed same h.prevBlockHash
    obtain ⟨h', l, eq⟩ := List.exists_cons_of_ne_nil known
    rw [eq] at chain valid fixed broken ⊢
    go_run
    go_call leads_headerContext (h := h) (h' := h') (l := l) (P := P) (fast := fast) (skip := skip)
      (good := good) (last := last) (w₁ := w₁) (w₂ := w₂) rt big math sort hashes jumps work code
      context points time types logs tables globals logger with q₂ heap
      ⟨e₂, verdict', type, fresh, error, code₂, nil⟩
    · exact ⟨chain, (ite_eq_right (List.cons_ne_nil _ _)).symm⟩
    · rw [one, flags]
    · rwa [ptr]
    · simp only [readMemory]
    · simp only [readMemory]
    cases e₂ with
    | some c₂ =>
      simp only [errorSize, reduceCtorEq, ite_false] at type fresh error now skirts
      refine Leads.mono ?_ fun _ => Or.inl
      go_run
      go_run
      go_return
      refine ⟨still, ?_, ?_, broken _ _ c₂ verdict' (refused rfl rfl (made _ (.head _)) error ?_)⟩
      · simp only [readMemory]
      · simp only [readMemory]
      · exact code₂ c₂ rfl
    | none =>
      simp only [ite_true] at type
      clear fresh error code₂ nil
      go_run
      refine .done (.inr ⟨rfl, _, ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, rfl,
        verdict, verdict'⟩)
      all_goals dsimp only
      · go_state
      all_goals first
        | with_reducible assumption
        | simp only [readMemory]

end BtcLean.Impl.ISA.RV64.Chain
