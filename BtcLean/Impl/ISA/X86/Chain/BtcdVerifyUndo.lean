import BtcLean.Impl.ISA.RV64.Chain.Go.Triples
import BtcLean.Impl.ISA.X86.Chain.DetachCells
import BtcLean.Impl.ISA.X86.Chain.DetachHead
import BtcLean.Impl.ISA.X86.Chain.DetachSlots
import BtcLean.Impl.ISA.X86.Chain.Go.Note
import BtcLean.Impl.ISA.X86.Chain.HoldTactic
import BtcLean.Impl.ISA.X86.Chain.HoldUndo
import BtcLean.Impl.ISA.X86.Chain.VerifyParts
import BtcLean.Impl.ISA.X86.Chain.VerifySite
import BtcLean.Impl.ISA.X86.Chain.VerifySlots

/-!
  # btcd's verifyReorganizationValidity undoes a block on x86-64

  Checked claims:
  * `leads_verifyUndo`: the last part of an iteration stores the block and its spent coins in
    the arrays, and it removes the block from the view.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
  (CoinState CoinView Given IndexView cursor mem_elements triple_owned triple_part
  word_owned word_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite} {J : VerifyPlace}
  {n : List (Word × Nat)} {s : BestStore} {t v p g u x y z w a b fs : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e k T : Nat} {q : Nat → Word} {o : Flags} {m : Memory}
  {B : BtcLean.Block} {vs : List BtcLean.Block}

set_option maxRecDepth 65536 in
/-- The last part of an iteration stores the block and removes it from the view. -/
theorem leads_verifyUndo (rt : Runtime G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g)
    (parts : Linked G.p VerifyPart.image m)
    (code : Linked G.p C.code m) (deep : G.deep + 512 ≤ depth) (deep' : C.deep ≤ depth)
    (site : VerifySite G S H g J) (slots : VerifySlots H.sp H.b p J m)
    (loop : DetachSlots H.sp J k m) (cells : DetachCells H.sp (cursor J.ds k) v x z w m)
    (own₄ : Owned (reads G.p) (writes G.p) 8 (x, 8))
    (own₅ : Owned (reads G.p) (writes G.p) 8 (z, 16))
    (own₆ : Owned (reads G.p) (writes G.p) 8 (u, 24))
    (place₆ : readLE m (H.sp + 368#64) 8 = u) (data : readLE m u 8 = a)
    (size : readLE m (u + 8#64) 8 = b)
    (run : HoldRun G V C S H ((u, 24) :: (z, 16) :: (x, 8) :: verifyFrame H.sp J) n s t l W c depth
      e q m)
    (here : J.vs[k]? = some v) (loaded : c.blocks w B (vs.length + 1)) (spent : c.spent (a, b) B)
    (settled : c.ahead = none) (view : c.view = some (p, B :: vs)) (inputs : c.inputs = some B)
    (passes : BlockPasses C.pow C.params (C.after vs) B)
    (fits : c.count + B.size ≤ T) (cheap : C.cost T ≤ e) :
    Leads G.p G.lib ⟨0x7a9af9#64, q, o, m, fs⟩ fun out => out.pc = 0x7a9867#64 ∧ out.fsBase = fs ∧
      DetachHead J (k + 1) out.regs ∧
      ∃ cs j, j ≤ c.count + B.size ∧ HoldRun G V C S H (verifyFrame H.sp J) n
        { s with coins := cs } t l W { c with view := some (p, vs), inputs := none, count := j }
          depth (e - C.cost T) out.regs out.mem ∧ VerifySlots H.sp H.b p J out.mem ∧
        Spares [(J.one, 8 * J.vs.length)] [(J.one + BitVec.ofNat 64 (8 * k), 8)] m out.mem ∧
        readLE out.mem (J.one + BitVec.ofNat 64 (8 * k)) 8 = w ∧
        Spares [(J.two, 24 * J.vs.length)] [(J.two + BitVec.ofNat 64 (24 * k), 24)] m out.mem ∧
        readLE out.mem (J.two + BitVec.ofNat 64 (24 * k)) 8 = a ∧
        readLE out.mem (J.two + BitVec.ofNat 64 (24 * k) + 8#64) 8 = b := by
  obtain ⟨back, base, chain, down, up, place, room, three⟩ := slots
  obtain ⟨store, cache, cache', index, high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  obtain ⟨room₁, size₁, one, room₂, size₂, two⟩ := loop
  obtain ⟨element, node, cell, error, pointer⟩ := cells
  obtain ⟨shown₁, input₁, shown₂, input₂, method, low⟩ := id store
  have lt : k < J.vs.length := (List.getElem?_eq_some_iff.mp here).1
  have flag := rt.flag
  x_hold_facts
  have far₁ : Away (J.one, 8 * J.vs.length) [(J.two, 24 * J.vs.length), (u, 24), (z, 16),
    (x, 8), (H.sp, 408), (H.sp + 408#64, 48)] := by region
  have far₂ : Away (J.two, 24 * J.vs.length) [(J.one, 8 * J.vs.length), (u, 24), (z, 16),
    (x, 8), (H.sp, 408), (H.sp + 408#64, 48)] := by region
  have part₁ := word_part J.one lt
  have part₂ := triple_part J.two lt
  have item₁ := word_owned own₁ lt
  have item₂ := triple_owned own₂ lt
  have small : ¬(BitVec.ofNat 64 J.vs.length).toNat < (BitVec.ofNat 64 k + 1#64).toNat := by
    bv_omega
  have more : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := (BitVec.ofNat_add k 1).symm
  obtain ⟨d₁, place₁⟩ : ∃ d, J.one + BitVec.ofNat 64 (8 * k) = d := ⟨_, rfl⟩
  obtain ⟨d₂, place₂⟩ : ∃ d, J.two + BitVec.ofNat 64 (24 * k) = d := ⟨_, rfl⟩
  rw [place₁] at part₁ item₁ ⊢
  rw [place₂] at part₂ item₂ ⊢
  have slot₁ : J.one + ((BitVec.ofNat 64 k + 1#64) <<< 3 + 18446744073709551608#64) = d₁ := by
    bv_omega
  have slot₂ : J.two + ((BitVec.ofNat 64 k + (1#64 + (BitVec.ofNat 64 k + 1#64) <<< 1)) <<< 3 +
      18446744073709551600#64) = d₂ + 8#64 := by bv_omega
  have slot₃ : J.two + ((BitVec.ofNat 64 k + (1#64 + (BitVec.ofNat 64 k + 1#64) <<< 1)) <<< 3 +
      18446744073709551608#64) = d₂ + 16#64 := by bv_omega
  have slot₄ : J.two + ((BitVec.ofNat 64 k + (1#64 + (BitVec.ofNat 64 k + 1#64) <<< 1)) <<< 3 +
      18446744073709551592#64) = d₂ := by bv_omega
  have away₁ : Away (d₁, 8) [(J.two, 24 * J.vs.length), (d₂, 24), (u, 24), (z, 16), (x, 8),
      (H.sp, 408), (H.sp + 408#64, 48)] :=
    away_cons ((far₁ _ (.head _)).mono part₁) (away_cons (((far₁ _ (.head _)).mono
      part₁).mono_right part₂) fun r mem => (far₁ r (.tail _ mem)).mono part₁)
  have away₂ : Away (d₂, 24) [(J.one, 8 * J.vs.length), (d₁, 8), (u, 24), (z, 16), (x, 8),
      (H.sp, 408), (H.sp + 408#64, 48)] :=
    away_cons ((far₂ _ (.head _)).mono part₂) (away_cons (((far₂ _ (.head _)).mono
      part₂).mono_right part₁) fun r mem => (far₂ r (.tail _ mem)).mono part₂)
  have bare : Skirts S.I [(d₁, 8), (d₂, 24)] :=
    List.forall_mem_cons.mpr ⟨fun x own hit => skirts (J.one, 8 * J.vs.length) (by simp) x own
      (part₁ x hit), List.forall_mem_singleton.mpr fun x own hit =>
        skirts (J.two, 24 * J.vs.length) (by simp) x own (part₂ x hit)⟩
  have cover : Covered ((d₁, 8) :: (d₂, 24) :: (u, 24) :: (z, 16) :: (x, 8) :: verifyFrame H.sp J)
      ((u, 24) :: (z, 16) :: (x, 8) :: verifyFrame H.sp J) := by
    refine List.forall_mem_cons.mpr ⟨⟨_, ?_, part₁⟩, List.forall_mem_cons.mpr ⟨⟨_, ?_, part₂⟩,
      fun r mem => ⟨r, mem, .refl⟩⟩⟩ <;> simp
  xgo_run
  rw [ite_eq_right small]
  xgo_run
  x_hold_meet 0x7a9b67 [0, 2, 3, 10, 11] with q₁ heap
  xgo_run
  rw [slot₁] at parts code ⊢
  refine leads_note (fun h => Spares [(J.one, 8 * J.vs.length)] [(d₁, 8)] m h ∧ readLE h d₁ 8 = w)
    ⟨.store (.of_same (by region)) .refl (.head _) _, by simp only [readMemory]⟩ fun kept₁ => ?_
  rw [ite_eq_right small]
  xgo_run
  rw [slot₂, slot₃] at parts code ⊢
  refine leads_note (fun h => Spares [(J.two, 24 * J.vs.length)] [(d₂, 24)] m h ∧
      readLE h (d₂ + 8#64) 8 = b)
    ⟨.store (.store (.of_same (by region)) (by region) (.head _) _) (by region) (.head _) _,
      by simp only [readMemory]⟩ fun kept₂ => ?_
  x_hold_meet 0x7a9c2c [6, 9 ↦ a, 10 ↦ x, 13, 15 ↦ u] with q₂ heap
  xgo_run 320
  rw [slot₄] at parts code ⊢
  have last₂ : readLE heap (d₂ + 8#64) 8 = b := by
    refine Eq.trans (Same.read (r := (J.two, 24 * J.vs.length)) ?_ (.trans ?_ part₂)) kept₂.2 <;>
      region
  refine leads_note (fun h => Spares [(J.two, 24 * J.vs.length)] [(d₂, 24)] m h ∧
      readLE h d₂ 8 = a ∧ readLE h (d₂ + 8#64) 8 = b)
    ⟨.store (kept₂.1.same (by region)) (by region) (.head _) _, by simp only [readMemory],
      by simp only [readMemory]⟩ fun kept₃ => ?_
  refine leads_note (fun h => Spares [(J.one, 8 * J.vs.length)] [(d₁, 8)] m h ∧
      readLE h d₁ 8 = w) ⟨kept₁.1.same ?one, (Same.read ?one part₁).trans kept₁.2⟩ fun kept₁ => ?_
  case one => region
  xgo_run
  x_hold_call (run.enter lib coins ?_ ?_ ?_).undo (B := B) (p := p) (vs := vs) (T := T) lib coins
    undo code deep' ?_ ?_ ?_ ?_ ?_ settled ?_ ?_ view inputs passes ?_ ?_
    with [cs, j, q₃, g₃, heap] ⟨le, ok⟩
  xgo_run
  x_hold_meet 0x7a9c8c [2 ↦ z, 0 ↦ 0#64, 3] with q₄ heap
  obtain ⟨y, mem, at_, some, ⟨list, -⟩, next⟩ :=
    (lists.same fun r mem => run.quiet r (kept r mem)).one.step here
  rw [at_] at element
  have shown := lists.shown _ (.tail _ (.tail _ (List.mem_append_left _ (mem_elements mem))))
  have away := run.clear _ (kept _ (.tail _ (.tail _ (List.mem_append_left _ (mem_elements mem)))))
  xgo_run
  rw [ite_eq_right lists.some.1]
  have less : (verifyFrame H.sp J).Sublist
      ((u, 24) :: (z, 16) :: (x, 8) :: verifyFrame H.sp J) :=
    ((List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _)).trans
      (List.sublist_cons_self _ _)
  rcases next with ⟨link, stop⟩ | ⟨link, other⟩
  · xgo_run
    xgo_run 44
    refine .done ⟨rfl, rfl, ⟨stop.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩, cs, j, le,
      (run.stores lib coins ?_ ?_).less less (fun r mem => ⟨r, mem, .refl⟩) ?_,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      kept₁.1.same ?one, (Same.read ?one part₁).trans kept₁.2, kept₃.1.same ?two,
      (Same.read ?two (.trans ?_ part₂)).trans kept₃.2.1,
      (Same.read ?two (.trans ?_ part₂)).trans kept₃.2.2⟩
    all_goals x_hold_side
  · xgo_run
    rw [ite_eq_right other.symm]
    xgo_run 44
    refine .done ⟨rfl, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, cs, j, le,
      (run.stores lib coins ?_ ?_).less less (fun r mem => ⟨r, mem, .refl⟩) ?_,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      kept₁.1.same ?one, (Same.read ?one part₁).trans kept₁.2, kept₃.1.same ?two,
      (Same.read ?two (.trans ?_ part₂)).trans kept₃.2.1,
      (Same.read ?two (.trans ?_ part₂)).trans kept₃.2.2⟩
    all_goals x_hold_side

end BtcLean.Impl.ISA.X86.Chain
