import BtcLean.Impl.ISA.RV64.Chain.BtcdProcessErrors
import BtcLean.Impl.ISA.RV64.Chain.BtcdProcessLogs
import BtcLean.Impl.ISA.RV64.Chain.HoldLine
import BtcLean.Impl.ISA.RV64.Chain.ProcessAsk

/-!
  # btcd's ProcessBlock looks for the block

  Checked claims:
  * `leads_processLook`: the function goes on if the database does not have the block. Otherwise
    it returns an error.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {O : OrphanView} {S : Given} {H : HoldSite}
  {n ms : List (Word × Nat)} {s s₀ : BestStore} {t : Word} {l : List BlockHeader}
  {W : Word → Word} {c c₀ : CoinState} {depth e k N : Nat} {back x fl fl₀ p p₀ d g w : Word}
  {B : BtcLean.Block} {j : Nat} {q : Nat → Word} {m : Memory} {f : List (BitVec 8) → Word}
  {T : Hash256 → List BlockHeader} {Z : SetView} {times : Nat → Prop} {K : Hash256}

set_option maxRecDepth 65536 in
/-- The function has the hash of the block. It writes a log line and asks for the block. -/
theorem leads_processLook
    (h : ProcessRun G V C S H n s t l W c depth e back x fl₀ p₀ B j q m)
    (flags : readLE m (H.sp + 240#64) 4 = fl) (slow : fl &&& 1#64 = 0#64)
    (libs : ProcessLibs G V C O H.b g w)
    (given : ProcessGiven G V C S H.b H.i H.v d g w Z times) (code : ProcessCode G C O m)
    (state : BlocksAt G V C S H.base H.b H.i H.v s₀ t c₀ W f T ms k)
    (kept : ∀ r ∈ ms, r ∈ H.kept) (status : s.status = s₀.status) (same : c.stored = c₀.stored)
    (deep : G.deep + 552 ≤ depth) (deep' : C.deep + 40 ≤ depth)
    (frame : Owned G.p.readable G.p.writable 8 (H.sp, 216))
    (spill : Owned G.p.readable G.p.writable 8 (H.sp + 224#64, 24)) (arg : q 10 = p)
    (text : Text G S p K.bytes) (fits : c.count ≤ N) (cheap : 6 * G.fee + C.cost N ≤ e) :
    Leads G.p G.lib ⟨0x2edb2a#64, q, m⟩ fun o => ∃ cs j', j' ≤ c.count ∧
      ProcessRun G V C S H n { s with coins := cs } t l W { c with count := j' } depth
        (e - (6 * G.fee + C.cost N)) back x fl p B j o.regs o.mem ∧
      (o.pc = 0x2edbd2#64 ∧ c₀.stored K = none ∨
        o.pc = 0x2ee06e#64 ∧ c₀.stored K ≠ none ∧ ProcessRefused H.sp o.mem) := by
  have rt := libs.best.rt
  have lib := libs.best.index
  have coins := libs.best.coins
  have jumps := code.best.jumps
  have parts := process_parts code.block
  obtain ⟨lt, lo, lf, trace⟩ := given.trace
  have run := h.run
  have chain := h.slots.chain
  hold_facts
  go_run 2
  refine (h.put (p' := p) lib coins (by region) (by simp only [readMemory]) rfl rfl).go fun h => ?_
  replace run := h.run
  have place := h.place
  hold_call run.stretch (rs := [(H.sp + 8#64, 48)]) (ls := [(H.sp + 8#64, 48), (H.sp + 136#64, 8)])
    lib coins ?_ ?_ (show 2 * G.fee ≤ e by omega) fun now => leads_processTrace rt jumps parts
      given.best.logs trace (show G.deep + 512 ≤ depth by omega) now frame run.top run.thread place
        text with [q₁, heap] ⟨⟩
  replace h := h.next run (rs := [(H.sp + 8#64, 48)]) (by region) spares
  replace place := h.place
  replace flags : readLE heap (H.sp + 240#64) 4 = fl :=
    (Same.read (r := (H.sp + 224#64, 24)) (by region) (by region)).trans flags
  go_run
  rw [ite_eq_left slow]
  go_run
  refine (ProcessRun.flag (g' := fl) h lib coins ?_ ?_ ?_ ?_).go fun h => ?_
  · hold_stores
  · simp only [readMemory]
    rw [← flags, clip_four]
  · simp only [↓readPut]
    exact top.symm
  · simp only [↓readPut]
  refine ProcessRun.exists (N := N) (K := K) h libs given
    code state kept status same deep deep' frame ?_ ?_ ?_ fits (by omega) ?_
  · simp only [↓readPut]
  · simp only [↓readPut]
    exact text
  · simp only [↓readPut]
    rfl
  intro cs j' q₂ heap₂ few answer nil h _ frozen
  simp only [↓readPut]
  rv_transport frozen
  replace run := h.run
  hold_facts
  replace place := h.place
  go_run
  cases stored : c₀.stored K with
  | none =>
    refine .done ⟨cs, j', few, (h.scratch lib coins (fun _ _ => rfl) ?_ ?_).less (by omega),
      .inl ⟨rfl, rfl⟩⟩
    · simp only [↓readPut]
      exact top.symm
    · simp only [↓readPut]
  | some B' =>
    simp only [Option.isSome_some, flagWord]
    refine (h.scratch lib coins (fun _ _ => rfl) ?_ ?_).go fun h => ?_
    · simp only [↓readPut]
      exact top.symm
    · simp only [↓readPut]
    replace run := h.run
    hold_call run.stretch (rs := processErrorRanges H.sp)
      (ls := (H.sp + 136#64, 8) :: processErrorRanges H.sp) lib coins ?_ ?_
      (show 2 * G.fee ≤ e - 2 * G.fee - (2 * G.fee + C.cost N) by omega)
      fun now => leads_processKnown rt jumps parts given.best.types
        (show G.deep + 512 ≤ depth by omega) now frame run.top run.thread place text
      with [q₃, heap₃] refused
    exact .done ⟨cs, j', few, (h.next run (by region) spares).less (by omega), .inr ⟨rfl,
      Option.some_ne_none B', refused⟩⟩

end BtcLean.Impl.ISA.RV64.Chain
