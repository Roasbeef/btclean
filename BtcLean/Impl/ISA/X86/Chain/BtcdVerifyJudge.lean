import BtcLean.Impl.ISA.X86.Chain.AttachCells
import BtcLean.Impl.ISA.X86.Chain.AttachHead
import BtcLean.Impl.ISA.X86.Chain.AttachSlots
import BtcLean.Impl.ISA.X86.Chain.DetachSlots
import BtcLean.Impl.ISA.X86.Chain.HoldCheck
import BtcLean.Impl.ISA.X86.Chain.HoldMark
import BtcLean.Impl.ISA.X86.Chain.HoldTactic
import BtcLean.Impl.ISA.RV64.Chain.SwitchBlock
import BtcLean.Impl.ISA.X86.Chain.VerifyParts
import BtcLean.Impl.ISA.X86.Chain.VerifySite
import BtcLean.Impl.ISA.X86.Chain.VerifySlots

/-!
  # btcd's verifyReorganizationValidity checks a block to attach on x86-64

  Checked claims:
  * `leads_verifyNext`: the loop goes on to the next element of the list.
  * `leads_verifyKnown`: the function adds a block to the view if the block is known to be
    valid.
  * `leads_verifyCheck`: it checks any other block, and it marks the node as valid.
  * `leads_verifyRefuse`: if the check fails, then the loop ends.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Given IndexView cursor mem_elements)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite} {J : VerifyPlace}
  {n : List (Word × Nat)} {s : BestStore} {t v x w p g fs : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e k T : Nat} {q : Nat → Word} {o : Flags} {m : Memory}
  {B : BtcLean.Block} {a : List BtcLean.Block}

/-- The loop goes on to the next element of the list. -/
theorem leads_verifyNext (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (parts : Linked G.p VerifyPart.image m)
    (site : VerifySite G S H g J) (slots : VerifySlots H.sp H.b p J m)
    (loop : DetachSlots H.sp J J.vs.length m) (count : AttachSlots H.sp J (k + 1) m)
    (cells : AttachCells H.sp (cursor J.ls k) v x w m)
    (run : HoldRun G V C S H ((x, 8) :: verifyFrame H.sp J) n s t l W c depth e q m)
    (here : J.ws[k]? = some v) :
    Leads G.p G.lib ⟨0x7a705f#64, q, o, m, fs⟩ fun out => out.pc = 0x7a6e41#64 ∧ out.fsBase = fs ∧
      AttachHead J (k + 1) out.regs ∧ out.mem = m ∧
        HoldRun G V C S H (verifyFrame H.sp J) n s t l W c depth e out.regs m := by
  obtain ⟨back, base, chain, down, up, view, room, three⟩ := slots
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
  xhold_facts
  xgo_run
  rw [ite_eq_right lists.some.2]
  rcases next with ⟨link, stop⟩ | ⟨link, other⟩
  · xgo_run
    xgo_run 108
    refine .done ⟨rfl, rfl, ⟨stop.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl,
      (run.stores lib coins ?_ ?_).less (List.sublist_cons_self _ _)
        (fun r mem => ⟨r, mem, .refl⟩) le_rfl⟩
    all_goals xhold_side
  · xgo_run
    rw [ite_eq_right other.symm]
    xgo_run 108
    refine .done ⟨rfl, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, (run.stores lib coins
      ?_ ?_).less (List.sublist_cons_self _ _) (fun r mem => ⟨r, mem, .refl⟩) le_rfl⟩
    all_goals xhold_side

/-- The flag for valid blocks is in the low byte of a status word. -/
private theorem valid_byte (x : Word) : BitVec.setWidth 8 x &&& 2#8 = 0#8 ↔ x &&& 2#64 = 0#64 := by
  bv_decide

set_option maxRecDepth 65536 in
/-- The function adds a block to the view if the block is known to be valid. -/
theorem leads_verifyKnown (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (undo : UndoLibrary G V C H.b g)
    (parts : Linked G.p VerifyPart.image m)
    (code : Linked G.p C.code m) (deep : C.deep ≤ depth)
    (site : VerifySite G S H g J) (slots : VerifySlots H.sp H.b p J m)
    (loop : DetachSlots H.sp J J.vs.length m) (count : AttachSlots H.sp J (k + 1) m)
    (cells : AttachCells H.sp (cursor J.ls k) v x w m)
    (own₄ : Owned (reads G.p) (writes G.p) 8 (x, 8))
    (run : HoldRun G V C S H ((x, 8) :: verifyFrame H.sp J) n s t l W c depth e q m)
    (here : J.ws[k]? = some v) (block : SwitchBlock G.base C S c.stored v B a)
    (loaded : c.blocks w B (a.length + 1)) (settled : c.ahead = none)
    (view : c.view = some (p, a)) (status : q 0 = W v) (valid : W v &&& 2#64 ≠ 0#64)
    (exist : C.exist (C.after a) B) (fits : c.count + 2 * B.size ≤ T) (cheap : 2 * C.cost T ≤ e) :
    Leads G.p G.lib ⟨0x7a6fb1#64, q, o, m, fs⟩ fun out => out.pc = 0x7a6e41#64 ∧ out.fsBase = fs ∧
      AttachHead J (k + 1) out.regs ∧ ∃ cs j, j ≤ c.count + 2 * B.size ∧
        HoldRun G V C S H (verifyFrame H.sp J) n { s with coins := cs } t l W
          { c with view := some (p, B :: a), inputs := none, count := j } depth (e - 2 * C.cost T)
          out.regs out.mem ∧ VerifySlots H.sp H.b p J out.mem ∧
            DetachSlots H.sp J J.vs.length out.mem ∧
        Same (J.one, 8 * J.vs.length) m out.mem ∧ Same (J.two, 24 * J.vs.length) m out.mem ∧
        Same (J.three, 8 * J.ws.length) m out.mem := by
  obtain ⟨back, base, chain, down, up, place, room, three⟩ := id slots
  obtain ⟨room₁, size₁, one, room₂, size₂, two⟩ := id loop
  obtain ⟨room₃, size₃, three'⟩ := id count
  obtain ⟨element, node, cell, pointer⟩ := id cells
  obtain ⟨store, cache, cache', index, high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  xhold_facts
  xgo_run
  rw [ite_eq_right (mt (valid_byte _).mp valid)]
  xgo_run
  xhold_call (run.enter lib coins ?_ ?_ ?_).fetch (B := B) (j := a.length + 1) (p := p) (vs' := a)
    (T := T) lib coins undo code deep ?_ ?_ cache' ?_ ?_ settled ?_ view block.passes ?_ ?_
    with [cs, j, q₁, g₁, heap] ⟨le, ok⟩
  xgo_run
  xhold_call (run.enter lib coins ?_ ?_ ?_).redo (B := B) (p := p) (vs := a) (T := T) lib coins
    undo code deep ?_ ?_ ?_ ?_ settled ?_ view rfl block.passes exist ?_ ?_
    with [cs', j', q₂, g₂, heap] ⟨le', ok'⟩
  xgo_run 174
  refine ((leads_verifyNext (p := p) (w := w) lib coins parts site
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
    (run.stores lib coins ?_ ?_) here).mono ?_)
  case refine_24 =>
    rintro ⟨at₁, q₁, g₁, heap₁, fs₁⟩ ⟨here₁, tls₁, head, same, run⟩
    dsimp only at here₁ tls₁ head same run
    subst same
    refine ⟨here₁, tls₁, head, cs', j', ?_, run.less (.refl _) (fun r mem => ⟨r, mem, .refl⟩) ?_,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals xhold_side
  all_goals xhold_side

set_option maxRecDepth 65536 in
/-- The function checks a block that is not known to be valid. If the block passes, then the
node gets a mark. -/
theorem leads_verifyCheck (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (parts : Linked G.p VerifyPart.image m)
    (code : Linked G.p C.code m) (locks : Linked G.p BtcdLockAMD64.image m)
    (states : Linked G.p BtcdIndexAMD64.image m) (deep : G.deep + 512 ≤ depth)
    (deep' : C.deep ≤ depth) (site : VerifySite G S H g J) (slots : VerifySlots H.sp H.b p J m)
    (loop : DetachSlots H.sp J J.vs.length m) (count : AttachSlots H.sp J (k + 1) m)
    (cells : AttachCells H.sp (cursor J.ls k) v x w m)
    (own₄ : Owned (reads G.p) (writes G.p) 8 (x, 8))
    (run : HoldRun G V C S H ((x, 8) :: verifyFrame H.sp J) n s t l W c depth e q m)
    (here : J.ws[k]? = some v) (known : (v + 112#64, 1) ∈ s.status)
    (block : SwitchBlock G.base C S c.stored v B a)
    (start : B.header.hash ≠ C.params.genesis.header.hash)
    (loaded : c.blocks w B (a.length + 1)) (settled : c.ahead = none)
    (view : c.view = some (p, a)) (status : q 0 = W v) (valid : W v &&& 2#64 = 0#64)
    (yes : C.accepts (C.after a) B) (fits : c.count + B.size ≤ T)
    (cheap : C.cost T + V.total s.dirty.card ≤ e) :
    Leads G.p G.lib ⟨0x7a6fb1#64, q, o, m, fs⟩ fun out => out.pc = 0x7a6e41#64 ∧ out.fsBase = fs ∧
      AttachHead J (k + 1) out.regs ∧ ∃ cs hs j, j ≤ c.count + B.size ∧
        HoldRun G V C S H (verifyFrame H.sp J) n
          { s with coins := cs, marks := hs, dirty := insert v s.dirty } t l (withFlag W v 2#64)
          { c with view := some (p, B :: a), inputs := none, count := j } depth
          (e - (C.cost T + V.total s.dirty.card)) out.regs out.mem ∧
        VerifySlots H.sp H.b p J out.mem ∧ DetachSlots H.sp J J.vs.length out.mem ∧
        Same (J.one, 8 * J.vs.length) m out.mem ∧ Same (J.two, 24 * J.vs.length) m out.mem ∧
        Same (J.three, 8 * J.ws.length) m out.mem := by
  obtain ⟨back, base, chain, down, up, place, room, three⟩ := id slots
  obtain ⟨room₁, size₁, one, room₂, size₂, two⟩ := id loop
  obtain ⟨room₃, size₃, three'⟩ := id count
  obtain ⟨element, node, cell, pointer⟩ := id cells
  obtain ⟨store, cache, cache', index, high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  obtain ⟨shown₃, input₃, place₃, -, -, -⟩ := id run.site
  xhold_facts
  xgo_run
  rw [ite_eq_left ((valid_byte _).mpr valid)]
  xgo_run
  xhold_call (run.enter lib coins ?_ ?_ ?_).accepted (p := p) (vs := a) (T := T) lib coins code yes
    deep' ?_ ?_ ?_ block.node settled ?_ ?_ view ?_ block.passes start ?_ ?_
    with [cs, j, q₁, g₁, heap] ⟨le, ok⟩
  xgo_run
  xhold_call (run.enter lib coins ?_ ?_ ?_).mark (b := 2#64) lib coins locks states ?_ ?_ deep ?_
    ?_ ?_ known block.node ?_ with [hs, W', q₂, g₂, heap] rfl
  xgo_run 174
  refine ((leads_verifyNext (p := p) (w := w) lib coins parts site
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
    (run.stores lib coins ?_ ?_) here).mono ?_)
  case refine_24 =>
    rintro ⟨at₁, q₁, g₁, heap₁, fs₁⟩ ⟨here₁, tls₁, head, same, run⟩
    dsimp only at here₁ tls₁ head same run
    subst same
    refine ⟨here₁, tls₁, head, cs, hs, j, le, run.less (.refl _) (fun r mem => ⟨r, mem, .refl⟩) ?_,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals xhold_side
  all_goals xhold_side

/-- If the check fails, then the loop ends. -/
theorem leads_verifyRefuse (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (parts : Linked G.p VerifyPart.image m)
    (code : Linked G.p C.code m) (deep' : C.deep ≤ depth) (site : VerifySite G S H g J)
    (slots : VerifySlots H.sp H.b p J m) (cells : AttachCells H.sp (cursor J.ls k) v x w m)
    (own₄ : Owned (reads G.p) (writes G.p) 8 (x, 8))
    (run : HoldRun G V C S H ((x, 8) :: verifyFrame H.sp J) n s t l W c depth e q m)
    (block : SwitchBlock G.base C S c.stored v B a)
    (start : B.header.hash ≠ C.params.genesis.header.hash)
    (loaded : c.blocks w B (a.length + 1)) (settled : c.ahead = none)
    (view : c.view = some (p, a)) (status : q 0 = W v) (valid : W v &&& 2#64 = 0#64)
    (no : ¬C.accepts (C.after a) B) (fits : c.count + B.size ≤ T) (cheap : C.cost T ≤ e) :
    Leads G.p G.lib ⟨0x7a6fb1#64, q, o, m, fs⟩ fun out => out.pc = 0x7a7085#64 ∧ out.fsBase = fs ∧
      out.regs 0 = ruleErrorTable ∧ ∃ cs j, j ≤ c.count + B.size ∧
        HoldRun G V C S H ((x, 8) :: verifyFrame H.sp J) n { s with coins := cs } t l W
          { c with view := none, inputs := none, count := j } depth (e - C.cost T) out.regs
            out.mem ∧
        VerifySlots H.sp H.b p J out.mem ∧ AttachCells H.sp (cursor J.ls k) v x w out.mem := by
  obtain ⟨back, base, chain, down, up, place, room, three⟩ := id slots
  obtain ⟨element, node, cell, pointer⟩ := id cells
  obtain ⟨store, cache, cache', index, high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  xhold_facts
  xgo_run
  rw [ite_eq_left ((valid_byte _).mpr valid)]
  xgo_run
  xhold_call (run.enter lib coins ?_ ?_ ?_).refused (p := p) (vs := a) (T := T) lib coins code no
    deep' ?_ ?_ ?_ block.node settled ?_ ?_ view ?_ block.passes start ?_ ?_
    with [cs, j, q₁, g₁, heap] ⟨le, ok⟩
  xgo_run
  refine .done ⟨rfl, rfl, ok, cs, j, le, run.stores lib coins ?_ ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals xhold_side

end BtcLean.Impl.ISA.X86.Chain
