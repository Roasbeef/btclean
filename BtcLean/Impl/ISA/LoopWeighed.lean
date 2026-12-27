import BtcLean.Impl.ISA.LoopRebuild
import BtcLean.Impl.ISA.LoopSpared

/-!
  # An opcode that lowers the signature budget of a tapscript

  In a tapscript the signature opcodes pop their operands, lower the budget of
  the input and push one item. The budget is a word in the record of the script
  path, and the position of the last OP_CODESEPARATOR stands in the same record.
  The layout is the same on both architectures.

  Checked claims:
  * If the main stack and the budget have the values of the rule and nothing
    else has changed, then the memory holds the new state of the rule.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SigVersion)

/-- The cells that a signature opcode changes in a tapscript: the depth and the
rows of the main stack, and the budget. -/
def weighedCells (pl : Place) : List (Word × Nat) :=
  [(pl.vm + 296, 8), (pl.main, 24 * pl.rows), (pl.tap + 60, 4)]

variable {j : Job} {v : Visit} {m heap : Memory} {err : Word} {cost more : Nat} {weight : Int}

/-- The numbers of these cells. -/
private theorem listed (pl : Place) (conds : Word) (room : Nat) :
    ∀ r ∈ weighedCells pl, ∃ k ∈ [1, 5, 9], (cells pl conds room .tapscript)[k]? = some r := by
  intro r mem
  simp only [weighedCells, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨1, by simp, rfl⟩
  · exact ⟨5, by simp, rfl⟩
  · exact ⟨9, by simp, rfl⟩

/-- The change of such an opcode is within the bound of the loop. -/
theorem weighed_spent (version : j.ctx.sigVersion = .tapscript)
    (spent : GoSpent j.H v.a.sp (slots v.a.sp :: weighedCells j.pl) cost m heap)
    (fee : cost ≤ more) :
    GoSpent j.H v.a.sp (slots v.a.sp :: cells j.pl v.conds v.room j.ctx.sigVersion) more m
      heap := by
  refine spent.wider (fun r mem => ?_) fee
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .head _
  · obtain ⟨k, _, eq⟩ := listed j.pl v.conds v.room r mem
    rw [version]
    exact .tail _ (List.mem_of_getElem? eq)

/-- A new main stack and a new budget give the new state of the rule. -/
theorem Given.weighed (g : Given j v m) (version : j.ctx.sigVersion = .tapscript)
    (spent : GoSpent j.H v.a.sp (slots v.a.sp :: weighedCells j.pl) cost m heap)
    (fee : cost + j.hoard weight v.room ≤ j.fee + j.hoard v.st.validationWeight v.room)
    (nil : err = 0) {J : Word → Prop} {items : List Item}
    (fresh : ∀ x, J x → j.H.live heap x ∧ ¬j.H.live m x)
    (stack : Stacked j.p (fun x => v.I x ∨ J x) heap (j.pl.vm + 296) j.pl.main j.pl.rows items)
    (left : readLE heap (j.pl.tap + 60) 4 = (BitVec.ofInt 32 weight).zeroExtend 64)
    (range : 0 ≤ weight ∧ weight < 2 ^ 31) :
    After j v m (.ok { v.st with stack := items.map Item.bytes, validationWeight := weight })
      err heap := by
  have wide := weighed_spent (v := v) version spent le_rfl
  have top : 48 ≤ v.a.top := g.area.2.ge
  have marks : ∀ r ∈ weighedCells j.pl, ∃ k ∈ [1, 5, 9],
      (cells j.pl v.conds v.room j.ctx.sigVersion)[k]? = some r := by
    rw [version]
    exact listed _ _ _
  refine ⟨_, wide, nil, J, v.conds, v.room, fee, fresh, .inl ⟨rfl, rfl⟩, ?_⟩
  refine g.holds.rebuild [1, 5, 9]
    (g.holds.calm g.frame top wide fun x new => (fresh x new).2)
    (fun i q at_ ne => (g.holds.others g.frame top spent [1, 5, 9] marks at_ ne).1)
    (fun r mem => owned_joined (g.holds.owned r mem) spent.grown fun x new => (fresh x new).2)
    (.inr ⟨items, rfl, stack⟩) (.inl ⟨by decide, by decide, rfl⟩)
    (.inl ⟨by decide, by decide, rfl⟩) (.inl ⟨by decide, rfl⟩) (.inl ⟨by decide, rfl⟩) (.inr ?_)
  have tap := g.holds.tap
  have inputs := g.holds.inputs (J := J) g.frame top wide
  have eighth := g.holds.others g.frame top spent [1, 5, 9] marks (i := 8)
    (q := (j.pl.tap + 24, 4)) (by rw [version]; rfl) (by decide)
  rw [version] at tap ⊢
  obtain ⟨line, position, -, -, seen, flag⟩ := tap
  refine ⟨line, (read_first eighth.1 eighth.2 le_rfl).trans position, left, range,
    seen.mono fun x s => ⟨s.1, .inl s.2⟩, ?_⟩
  exact (Taproot.read_kept (fun x mem => (inputs x mem).2) (seen.mono fun _ s => s.2)).trans flag

end BtcLean.Impl.ISA.Loop
