import BtcLean.Impl.ISA.RV64.Chain.BtcdProcessKnown
import BtcLean.Impl.ISA.RV64.Chain.BtcdProcessPool
import BtcLean.Impl.ISA.RV64.Chain.ProcessStop

/-!
  # btcd's ProcessBlock refuses a known block

  Checked claims:
  * `leads_processFirst`: the function goes on if neither the database nor the orphan pool has
    the block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {O : OrphanView} {S : Given} {H : HoldSite}
  {hs ms os : List (Word × Nat)} {s : BestStore} {t : Word} {W : Word → Word}
  {c : CoinState} {depth e k N : Nat} {back x fl fl₀ p p₀ d g w : Word} {B : BtcLean.Block} {j : Nat}
  {bxs : List Word} {f : List (BitVec 8) → Word} {T : Hash256 → List BlockHeader} {P : Orphans}
  {q : Nat → Word} {m : Memory} {Z : SetView} {times : Nat → Prop} {K : Hash256}

/-- The function has the hash of the block. It looks for the block in the database and in the
orphan pool. -/
theorem leads_processFirst
    (h : ProcessState G V C O S H s t W c depth e back x fl₀ p₀ B j bxs hs ms os f T k P q m)
    (flags : readLE m (H.sp + 240#64) 4 = fl) (slow : fl &&& 1#64 = 0#64)
    (libs : ProcessLibs G V C O H.b g w)
    (given : ProcessGiven G V C S H.b H.i H.v d g w Z times) (deep : G.deep + 552 ≤ depth)
    (deep' : C.deep + 40 ≤ depth) (frame : Owned G.p.readable G.p.writable 8 (H.sp, 216))
    (spill : Owned G.p.readable G.p.writable 8 (H.sp + 224#64, 24)) (arg : q 10 = p)
    (text : Text G S p K.bytes) (fits : c.count ≤ N) (cheap : 8 * G.fee + C.cost N ≤ e) :
    Leads G.p G.lib ⟨0x2edb2a#64, q, m⟩ fun o =>
      (o.pc = 0x2edbf2#64 ∧ c.stored K = none ∧ P K = none ∧
        ProcessLater G V C O S H s t W c depth (e - (8 * G.fee + C.cost N)) back x fl p B j bxs ms
          os f T k P o) ∨
      (c.stored K ≠ none ∨ P K ≠ none) ∧
        ProcessFails G V C O S H s t W c depth back x fl ms os f T k P o := by
  have lib := libs.best.index
  have base := h.base
  subst base
  refine ((leads_processLook h.run flags slow libs given h.code h.blocks (fun r mem => (h.store.grants r
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ mem)))).1) rfl rfl
    deep deep' frame spill arg text fits (by omega)).frozen G.keep).bind
    fun ⟨pc, q₁, heap⟩ ⟨⟨cs, i, few, run, ends⟩, frozen⟩ => ?_
  replace h := h.next lib libs.orphans run (h.code.frozen frozen)
  rcases ends with ⟨rfl, none⟩ | ⟨rfl, some, refused⟩
  · refine ((leads_processPool h.run libs given h.code h.pool (fun r mem => (h.store.grants r
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ mem)))).1)
      (by omega) frame spill text (by omega)).frozen G.keep).mono
      fun ⟨pc, q₂, heap₂⟩ ⟨⟨run, ends⟩, frozen⟩ => ?_
    replace h := h.next lib libs.orphans (cs := cs) (i := i) run (h.code.frozen frozen)
    rcases ends with ⟨rfl, none'⟩ | ⟨rfl, some, refused⟩
    · exact .inl ⟨rfl, none, none', ProcessState.later (s := s) (c := c) h few (by omega)⟩
    · exact .inr ⟨.inr some, .orphanKnown, _, cs, i, rfl, few, refused, h.stop⟩
  · exact .done (.inr ⟨.inl some, .known, _, cs, i, rfl, few, refused, h.stop⟩)

end BtcLean.Impl.ISA.RV64.Chain
