import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.AttachCells
import BtcLean.Impl.ISA.RV64.Chain.AttachHead
import BtcLean.Impl.ISA.RV64.Chain.AttachSlots
import BtcLean.Impl.ISA.RV64.Chain.DetachSlots
import BtcLean.Impl.ISA.RV64.Chain.HoldCheck
import BtcLean.Impl.ISA.RV64.Chain.HoldMark
import BtcLean.Impl.ISA.RV64.Chain.HoldTactic
import BtcLean.Impl.ISA.RV64.Chain.SwitchBlock
import BtcLean.Impl.ISA.RV64.Chain.VerifyParts
import BtcLean.Impl.ISA.RV64.Chain.VerifySite
import BtcLean.Impl.ISA.RV64.Chain.VerifySlots

/-!
  # btcd's verifyReorganizationValidity checks a block to attach

  Checked claims:
  * `leads_verifyNext`: the loop goes on to the next element of the list.
  * `leads_verifyKnown`: the function adds a block to the view if the block is known to be
    valid.
  * `leads_verifyCheck`: it checks any other block, and it marks the node as valid.
  * `leads_verifyRefuse`: if the check fails, then the loop ends.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite} {J : VerifyPlace}
  {n : List (Word × Nat)} {s : BestStore} {t v x w p g : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e k T : Nat} {q : Nat → Word} {m : Memory}
  {B : BtcLean.Block} {a : List BtcLean.Block}

/-- The loop goes on to the next element of the list. -/
theorem leads_verifyNext (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (parts : Linked G.p VerifyPart.image m)
    (site : VerifySite G S H g J) (slots : VerifySlots H.sp H.b p J m)
    (loop : DetachSlots H.sp J J.vs.length m) (count : AttachSlots H.sp J (k + 1) m)
    (cells : AttachCells H.sp (cursor J.ls k) v x w m)
    (run : HoldRun G V C S H ((x, 8) :: verifyFrame H.sp J) n s t l W c depth e q m)
    (here : J.ws[k]? = some v) :
    Leads G.p G.lib ⟨0x2de534#64, q, m⟩ fun o => o.pc = 0x2de3e8#64 ∧
      AttachHead J (k + 1) o.regs ∧ o.mem = m ∧
        HoldRun G V C S H (verifyFrame H.sp J) n s t l W c depth e o.regs m := by
  obtain ⟨back, chain, down, up, view, room, three⟩ := slots
  obtain ⟨room₁, size₁, one, room₂, size₂, two⟩ := loop
  obtain ⟨room₃, size₃, three'⟩ := count
  obtain ⟨element, node, cell, pointer⟩ := cells
  obtain ⟨store, cache, cache', index, high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  obtain ⟨y, mem, at_, some, ⟨list, -⟩, next⟩ :=
    (lists.same fun r mem => run.quiet r (kept r mem)).two.step here
  rw [at_] at element
  have shown := lists.shown _ (.tail _ (.tail _ (List.mem_append_right _ (mem_elements mem))))
  have away := run.clear _ (kept _ (.tail _ (.tail _ (List.mem_append_right _ (mem_elements mem)))))
  hold_facts
  go_run
  rw [ite_eq_right lists.some.2]
  rcases next with ⟨link, stop⟩ | ⟨link, other⟩
  · go_run
    go_run 50
    refine .done ⟨rfl, ⟨stop.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, (run.scratch lib coins
      ?_ ?_ ?_).less (List.sublist_cons_self _ _) (fun r mem => ⟨r, mem, .refl⟩) le_rfl⟩
    all_goals hold_side
  · go_run
    rw [ite_eq_right other.symm]
    go_run 50
    refine .done ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, (run.scratch lib coins
      ?_ ?_ ?_).less (List.sublist_cons_self _ _) (fun r mem => ⟨r, mem, .refl⟩) le_rfl⟩
    all_goals hold_side

set_option maxRecDepth 65536 in
/-- The function adds a block to the view if the block is known to be valid. -/
theorem leads_verifyKnown (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (undo : UndoLibrary G V C H.b g)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (parts : Linked G.p VerifyPart.image m)
    (code : Linked G.p C.code m) (deep : C.deep ≤ depth)
    (site : VerifySite G S H g J) (slots : VerifySlots H.sp H.b p J m)
    (loop : DetachSlots H.sp J J.vs.length m) (count : AttachSlots H.sp J (k + 1) m)
    (cells : AttachCells H.sp (cursor J.ls k) v x w m)
    (own₄ : Owned G.p.readable G.p.writable 8 (x, 8))
    (run : HoldRun G V C S H ((x, 8) :: verifyFrame H.sp J) n s t l W c depth e q m)
    (here : J.ws[k]? = some v) (block : SwitchBlock G C S c.stored v B a)
    (loaded : c.blocks w B (a.length + 1)) (settled : c.ahead = none)
    (view : c.view = some (p, a)) (status : q 10 = W v) (valid : W v &&& 2#64 ≠ 0#64)
    (exist : C.exist (C.after a) B) (fits : c.count + 2 * B.size ≤ T) (cheap : 2 * C.cost T ≤ e) :
    Leads G.p G.lib ⟨0x2de4dc#64, q, m⟩ fun o => o.pc = 0x2de3e8#64 ∧
      AttachHead J (k + 1) o.regs ∧ ∃ cs j, j ≤ c.count + 2 * B.size ∧
        HoldRun G V C S H (verifyFrame H.sp J) n { s with coins := cs } t l W
          { c with view := some (p, B :: a), inputs := none, count := j } depth (e - 2 * C.cost T)
          o.regs o.mem ∧ VerifySlots H.sp H.b p J o.mem ∧ DetachSlots H.sp J J.vs.length o.mem ∧
        Same (J.one, 8 * J.vs.length) m o.mem ∧ Same (J.two, 24 * J.vs.length) m o.mem ∧
        Same (J.three, 8 * J.ws.length) m o.mem := by
  obtain ⟨back, chain, down, up, place, room, three⟩ := id slots
  obtain ⟨room₁, size₁, one, room₂, size₂, two⟩ := id loop
  obtain ⟨room₃, size₃, three'⟩ := id count
  obtain ⟨element, node, cell, pointer⟩ := id cells
  obtain ⟨store, cache, cache', index, high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  hold_facts
  go_run
  rw [ite_eq_right valid]
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).fetch (B := B) (j := a.length + 1) (p := p) (vs' := a)
    (T := T) lib coins undo code deep ?_ ?_ cache' ?_ ?_ settled ?_ view block.passes ?_ ?_ ?_
    with [cs, j, q₁, heap] ⟨le, ok⟩
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).redo (B := B) (p := p) (vs := a) (T := T) lib coins
    undo code deep ?_ ?_ ?_ ?_ settled ?_ view rfl block.passes exist ?_ ?_ ?_
    with [cs', j', q₂, heap] ⟨le', ok'⟩
  go_run 190
  refine ((leads_verifyNext (p := p) (w := w) lib coins jumps parts site
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
    (run.scratch lib coins ?_ ?_ ?_) here).mono ?_)
  case refine_24 =>
    rintro ⟨at₁, q₃, heap₃⟩ ⟨here₁, head, same, run⟩
    dsimp only at here₁ head same run
    subst same
    refine ⟨here₁, head, cs', j', ?_, run.less (.refl _) (fun r mem => ⟨r, mem, .refl⟩) ?_,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals hold_side
  all_goals hold_side

set_option maxRecDepth 65536 in
/-- The function checks a block that is not known to be valid. If the block passes, then the
node gets a mark. -/
theorem leads_verifyCheck (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (parts : Linked G.p VerifyPart.image m)
    (code : Linked G.p C.code m) (locks : Linked G.p BtcdLockRV64.image m)
    (states : Linked G.p BtcdIndexRV64.image m) (deep : G.deep + 512 ≤ depth)
    (deep' : C.deep ≤ depth) (site : VerifySite G S H g J) (slots : VerifySlots H.sp H.b p J m)
    (loop : DetachSlots H.sp J J.vs.length m) (count : AttachSlots H.sp J (k + 1) m)
    (cells : AttachCells H.sp (cursor J.ls k) v x w m)
    (own₄ : Owned G.p.readable G.p.writable 8 (x, 8))
    (run : HoldRun G V C S H ((x, 8) :: verifyFrame H.sp J) n s t l W c depth e q m)
    (here : J.ws[k]? = some v) (known : (v + 112#64, 1) ∈ s.status)
    (block : SwitchBlock G C S c.stored v B a)
    (start : B.header.hash ≠ C.params.genesis.header.hash)
    (loaded : c.blocks w B (a.length + 1)) (settled : c.ahead = none)
    (view : c.view = some (p, a)) (status : q 10 = W v) (valid : W v &&& 2#64 = 0#64)
    (yes : C.accepts (C.after a) B) (fits : c.count + B.size ≤ T)
    (cheap : C.cost T + V.total s.dirty.card ≤ e) :
    Leads G.p G.lib ⟨0x2de4dc#64, q, m⟩ fun o => o.pc = 0x2de3e8#64 ∧
      AttachHead J (k + 1) o.regs ∧ ∃ cs hs j, j ≤ c.count + B.size ∧
        HoldRun G V C S H (verifyFrame H.sp J) n
          { s with coins := cs, marks := hs, dirty := insert v s.dirty } t l (withFlag W v 2#64)
          { c with view := some (p, B :: a), inputs := none, count := j } depth
          (e - (C.cost T + V.total s.dirty.card)) o.regs o.mem ∧
        VerifySlots H.sp H.b p J o.mem ∧ DetachSlots H.sp J J.vs.length o.mem ∧
        Same (J.one, 8 * J.vs.length) m o.mem ∧ Same (J.two, 24 * J.vs.length) m o.mem ∧
        Same (J.three, 8 * J.ws.length) m o.mem := by
  obtain ⟨back, chain, down, up, place, room, three⟩ := id slots
  obtain ⟨room₁, size₁, one, room₂, size₂, two⟩ := id loop
  obtain ⟨room₃, size₃, three'⟩ := id count
  obtain ⟨element, node, cell, pointer⟩ := id cells
  obtain ⟨store, cache, cache', index, high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  obtain ⟨shown₃, input₃, place₃, -, -, -⟩ := id run.site
  hold_facts
  go_run
  rw [ite_eq_left valid]
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).accepted (p := p) (vs := a) (T := T) lib coins code yes
    deep' ?_ ?_ ?_ block.node settled ?_ ?_ view ?_ block.passes start ?_ ?_ ?_
    with [cs, j, q₁, heap] ⟨le, ok⟩
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).mark (b := 2#64) lib coins locks states ?_ ?_ deep ?_
    ?_ ?_ known block.node ?_ ?_ with [hs, W', q₂, heap] rfl
  go_run 190
  refine ((leads_verifyNext (p := p) (w := w) lib coins jumps parts site
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
    (run.scratch lib coins ?_ ?_ ?_) here).mono ?_)
  case refine_24 =>
    rintro ⟨at₁, q₃, heap₃⟩ ⟨here₁, head, same, run⟩
    dsimp only at here₁ head same run
    subst same
    refine ⟨here₁, head, cs, hs, j, le, run.less (.refl _) (fun r mem => ⟨r, mem, .refl⟩) ?_,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals hold_side
  all_goals hold_side

/-- If the check fails, then the loop ends. -/
theorem leads_verifyRefuse (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (parts : Linked G.p VerifyPart.image m)
    (code : Linked G.p C.code m) (deep' : C.deep ≤ depth) (site : VerifySite G S H g J)
    (slots : VerifySlots H.sp H.b p J m) (cells : AttachCells H.sp (cursor J.ls k) v x w m)
    (own₄ : Owned G.p.readable G.p.writable 8 (x, 8))
    (run : HoldRun G V C S H ((x, 8) :: verifyFrame H.sp J) n s t l W c depth e q m)
    (block : SwitchBlock G C S c.stored v B a)
    (start : B.header.hash ≠ C.params.genesis.header.hash)
    (loaded : c.blocks w B (a.length + 1)) (settled : c.ahead = none)
    (view : c.view = some (p, a)) (status : q 10 = W v) (valid : W v &&& 2#64 = 0#64)
    (no : ¬C.accepts (C.after a) B) (fits : c.count + B.size ≤ T) (cheap : C.cost T ≤ e) :
    Leads G.p G.lib ⟨0x2de4dc#64, q, m⟩ fun o => o.pc = 0x2de54c#64 ∧
      o.regs 10 = ruleErrorTable ∧ ∃ cs j, j ≤ c.count + B.size ∧
        HoldRun G V C S H ((x, 8) :: verifyFrame H.sp J) n { s with coins := cs } t l W
          { c with view := none, inputs := none, count := j } depth (e - C.cost T) o.regs o.mem ∧
        VerifySlots H.sp H.b p J o.mem ∧ AttachCells H.sp (cursor J.ls k) v x w o.mem := by
  obtain ⟨back, chain, down, up, place, room, three⟩ := id slots
  obtain ⟨element, node, cell, pointer⟩ := id cells
  obtain ⟨store, cache, cache', index, high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  hold_facts
  go_run
  rw [ite_eq_left valid]
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).refused (p := p) (vs := a) (T := T) lib coins code no
    deep' ?_ ?_ ?_ block.node settled ?_ ?_ view ?_ block.passes start ?_ ?_ ?_
    with [cs, j, q₁, heap] ⟨le, ok⟩
  go_run
  refine .done ⟨rfl, ok, cs, j, le, run.scratch lib coins ?_ ?_ ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals hold_side

end BtcLean.Impl.ISA.RV64.Chain
