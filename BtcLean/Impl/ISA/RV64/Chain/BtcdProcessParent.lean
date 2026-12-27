import BtcLean.Impl.ISA.RV64.Chain.ProcessAsk
import BtcLean.Impl.ISA.RV64.Chain.ProcessStop

/-!
  # btcd's ProcessBlock looks for the parent of a block

  Checked claims:
  * `leads_processParent`: the function calls blockExists for the hash of the previous block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {O : OrphanView} {S : Given} {H : HoldSite}
  {hs ms os : List (Word × Nat)} {s : BestStore} {t : Word} {W : Word → Word}
  {c : CoinState} {depth e k N : Nat} {back x fl p d g w : Word} {B : BtcLean.Block} {j : Nat}
  {bxs : List Word} {f : List (BitVec 8) → Word} {T : Hash256 → List BlockHeader} {P : Orphans}
  {q : Nat → Word} {m : Memory} {Z : SetView} {times : Nat → Prop}

set_option maxRecDepth 65536 in
/-- The function asks whether the database has the parent. -/
theorem leads_processParent
    (h : ProcessState G V C O S H s t W c depth e back x fl p B j bxs hs ms os f T k P q m)
    (libs : ProcessLibs G V C O H.b g w)
    (given : ProcessGiven G V C S H.b H.i H.v d g w Z times) (deep : G.deep + 552 ≤ depth)
    (deep' : C.deep + 40 ≤ depth) (frame : Owned G.p.readable G.p.writable 8 (H.sp, 288))
    (spill : Owned G.p.readable G.p.writable 8 (H.sp + 296#64, 24))
    (slot : readLE m (H.sp + 112#64) 8 = S.data x)
    (text : Text G S (S.data x + 4#64) B.header.prevBlockHash.bytes) (fits : c.count ≤ N)
    (cheap : 2 * G.fee + C.cost N ≤ e) :
    Leads G.p G.lib ⟨0x2ea1ac#64, q, m⟩ fun o =>
      ProcessLater G V C O S H s t W c depth (e - (2 * G.fee + C.cost N)) back x fl p B j bxs
          ms os f T k P o ∧
        (o.pc = 0x2ea1c6#64 ∧ c.stored B.header.prevBlockHash ≠ none ∨
          o.pc = 0x2ea2da#64 ∧ c.stored B.header.prevBlockHash = none ∧
            readLE o.mem (H.sp + 120#64) 8 = S.data x + 4#64) := by
  have lib := libs.best.index
  have coins := libs.best.coins
  have parts := process_parts h.code.block
  have main := h.run
  have run := main.run
  obtain ⟨-, chain, block, flags, -, -, -⟩ := main.slots
  hold_facts
  go_run
  refine leads_read (a := H.sp + 120#64) (w := S.data x + 4#64) (z := 8)
    (by simp only [readMemory]) fun slot' => ?_
  refine (h.scratch lib coins libs.orphans ?_ ?_ ?_).go fun h => ?_
  · hold_stores
  · simp only [↓readPut]
    exact top.symm
  · simp only [↓readPut]
  refine h.run.exists (N := N) (K := B.header.prevBlockHash) libs given h.code h.blocks
    (fun r mem => (h.store.grants r (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ mem)))).1) rfl rfl deep deep' frame ?_ ?_ ?_ fits cheap
      fun cs i q₂ heap₂ few answer nil run spares frozen => ?_
  · simp only [↓readPut]
  · simp only [↓readPut]
    exact text
  · simp only [↓readPut]
    rfl
  simp only [↓readPut]
  have code := h.code.frozen frozen
  replace h := h.next lib libs.orphans run code
  have parts := process_parts code.block
  replace run := h.run.run
  have apart := run.apart
  replace slot' : readLE heap₂ (H.sp + 120#64) 8 = S.data x + 4#64 :=
    Eq.trans (Same.read (by region) .refl) slot'
  hold_facts
  cases stored : c.stored B.header.prevBlockHash with
  | none =>
    rw [stored] at answer
    change q₂ 10 = 0#64 at answer
    go_run
    exact .done ⟨ProcessState.later (s := s) (c := c) (h.scratch (heap := heap₂) lib coins
      libs.orphans (fun _ _ => rfl) (by simp only [↓readPut]; exact top.symm)
        (by simp only [↓readPut])) few le_rfl, .inr ⟨rfl, rfl, slot'⟩⟩
  | some B' =>
    rw [stored] at answer
    change q₂ 10 = 1#64 at answer
    go_run
    exact .done ⟨ProcessState.later (s := s) (c := c) (h.scratch (heap := heap₂) lib coins
      libs.orphans (fun _ _ => rfl) (by simp only [↓readPut]; exact top.symm)
        (by simp only [↓readPut])) few le_rfl, .inl ⟨rfl, Option.some_ne_none B'⟩⟩

end BtcLean.Impl.ISA.RV64.Chain
