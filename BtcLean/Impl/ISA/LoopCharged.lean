import BtcLean.Impl.ISA.LoopRebuild
import BtcLean.Impl.ISA.LoopSpared

/-!
  # An opcode that charges the signature budget of a tapscript

  In a tapscript btcd's opcodeCheckSig and opcodeCheckSigAdd pop their operands,
  lower the budget of the input and push one item. The layout is the same on
  both architectures.

  Checked claims:
  * The changes of such an opcode are within the bound of the loop.
  * If the main stack and the budget have the values of the rule and nothing else
    has changed, then the memory holds the new state of the rule.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SigVersion)

/-- The places that such an opcode changes: the depth and the rows of the main stack, and the
budget. -/
def tapPlaces (pl : Place) : List (Word × Nat) :=
  [(pl.vm + 296, 8), (pl.main, 24 * pl.rows), (pl.tap + 60, 4)]

variable {j : Job} {v : Visit} {m heap : Memory} {err : Word} {cost more : Nat} {w : Int}

/-- These places are cells of the loop. -/
private theorem listed (pl : Place) (conds : Word) (room : Nat) {version : SigVersion}
    (tap : version = .tapscript) :
    ∀ r ∈ tapPlaces pl, ∃ k ∈ [1, 5, 9], (cells pl conds room version)[k]? = some r := by
  subst tap
  intro r mem
  simp only [tapPlaces, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨1, by simp, rfl⟩
  · exact ⟨5, by simp, rfl⟩
  · exact ⟨9, by simp, rfl⟩

/-- The change of such an opcode is within the bound of the loop. -/
theorem charged_spent (tap : j.ctx.sigVersion = .tapscript)
    (spent : GoSpent j.H v.a.sp (slots v.a.sp :: tapPlaces j.pl) cost m heap)
    (fee : cost ≤ more) :
    GoSpent j.H v.a.sp (slots v.a.sp :: cells j.pl v.conds v.room j.ctx.sigVersion) more m
      heap := by
  refine spent.wider (fun r mem => ?_) fee
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .head _
  obtain ⟨k, _, eq⟩ := listed j.pl v.conds v.room tap r mem
  exact .tail _ (List.mem_of_getElem? eq)

/-- A new main stack and a new budget give the new state of the rule. A lower budget has a lower
reserve, which can pay for the change. -/
theorem Given.charged (g : Given j v m) (tap : j.ctx.sigVersion = .tapscript)
    (spent : GoSpent j.H v.a.sp (slots v.a.sp :: tapPlaces j.pl) cost m heap)
    (fee : cost + j.hoard w v.room ≤ j.fee + j.hoard v.st.validationWeight v.room)
    (nil : err = 0) {J : Word → Prop} {items : List Item}
    (fresh : ∀ x, J x → j.H.live heap x ∧ ¬j.H.live m x)
    (stack : Stacked j.p (fun x => v.I x ∨ J x) heap (j.pl.vm + 296) j.pl.main j.pl.rows items)
    (left : readLE heap (j.pl.tap + 60) 4 = (BitVec.ofInt 32 w).zeroExtend 64)
    (range : 0 ≤ w ∧ w < 2 ^ 31) :
    After j v m (.ok { v.st with stack := items.map Item.bytes, validationWeight := w }) err
      heap := by
  have wide := charged_spent (v := v) tap spent le_rfl
  have top : 48 ≤ v.a.top := g.area.2.ge
  have calm := g.holds.calm g.frame top wide fun x new => (fresh x new).2
  have others := fun i q at_ ne =>
    g.holds.others (i := i) (q := q) g.frame top spent [1, 5, 9] (listed _ _ _ tap) at_ ne
  refine ⟨_, wide, nil, J, v.conds, v.room, fee, fresh, .inl ⟨rfl, rfl⟩, ?_⟩
  refine g.holds.rebuild [1, 5, 9] calm (fun i q at_ ne => (others i q at_ ne).1)
    (fun r mem => owned_joined (g.holds.owned r mem) spent.grown fun x new => (fresh x new).2)
    (.inr ⟨items, rfl, stack⟩) (.inl ⟨by decide, by decide, rfl⟩)
    (.inl ⟨by decide, by decide, rfl⟩) (.inl ⟨by decide, rfl⟩) (.inl ⟨by decide, rfl⟩) (.inr ?_)
  have old := g.holds.tap
  have at_ : (cells j.pl v.conds v.room j.ctx.sigVersion)[8]? = some (j.pl.tap + 24, 4) := by
    rw [tap]
    rfl
  have ⟨still, fits⟩ := others 8 _ at_ (by decide)
  rw [tap] at old ⊢
  obtain ⟨line, position, _, _, flag, off⟩ := old
  exact ⟨line, (read_first still fits le_rfl).trans position, left, range,
    flag.mono fun x h => ⟨h.1, (calm.1 x h.2).1⟩,
    (ISA.Taproot.read_kept (fun x h => (calm.1 x h.2).2) flag).trans off⟩

end BtcLean.Impl.ISA.Loop
