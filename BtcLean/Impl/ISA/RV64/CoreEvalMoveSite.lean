import BtcLean.Impl.ISA.RV64.CoreEvalReach
import BtcLean.Impl.ISA.RV64.CoreEvalMoveSteps
import BtcLean.Impl.ISA.RV64.CoreEvalShift

/-!
  # A loop step that moves one header down on RV64

  OP_2ROT and OP_ROLL remove elements from the middle of the stack. The code
  moves each header after them to a lower place. One step clears the header
  that it moves and releases the block of the element that was at the lower
  place. That place is empty after the first steps.

  Checked claims:
  * `Loaded.move`: one step of the loop keeps a valid state.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

/-- The code at `loop` moves the header that is `d` bytes above `dst` to `dst`.
X8 holds its address. The code then calls the release of the block that was
there. With and without this call it goes on at `skip`. -/
def MoveCode (d loop skip : Nat) : Prop :=
  ∀ ⦃p : Permissions⦄ ⦃m : Memory⦄ ⦃E : EvalCall⦄ ⦃dst a0 b0 b1 b2 : Word⦄ ⦃c : Nat⦄
    ⦃r : Nat → Word⦄, Linked p m → Room p 65776 1744 0 E.sp → Span p.readable dst (d + 24) →
    Span p.writable dst (d + 24) → dst.toNat % 8 = 0 → r 8 = dst + word d → readLE m dst 8 = a0 →
    readLE m (dst + 16#64) 8 = a0 + word c → readLE m (dst + word d) 8 = b0 →
    readLE m (dst + word d + 8#64) 8 = b1 → readLE m (dst + word d + 16#64) 8 = b2 →
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 loop, r, m⟩ fun t =>
      Changes ((dst, 24) :: (dst + word d, 24) :: spots E.sp []) m t.mem ∧
      (readLE t.mem dst 8 = b0 ∧ readLE t.mem (dst + 8#64) 8 = b1 ∧
        readLE t.mem (dst + 16#64) 8 = b2) ∧
      (readLE t.mem (dst + word d) 8 = 0#64 ∧ readLE t.mem (dst + word d + 8#64) 8 = 0#64 ∧
        readLE t.mem (dst + word d + 16#64) 8 = 0#64) ∧
      (∀ j ∈ 2 :: saved, t.regs j = r j) ∧
      if a0 = 0#64 then t.pc = evalEntry + BitVec.ofNat 64 skip
      else t.pc = (HeapService.delete).base ∧ t.regs 1 = evalEntry + BitVec.ofNat 64 skip ∧
        t.regs 10 = a0 ∧ t.regs 11 = word c

/-- A store to a field of the second object. -/
theorem secondStore {w k : Nat} {a q v : Word} {m heap : Memory} {x : Word × Nat}
    {rs : List (Word × Nat)} (h : Changes (x :: (a + q, w) :: rs) m heap) (o : Word)
    (fit : (o - q).toNat + k ≤ w) :
    Changes (x :: (a + q, w) :: rs) m (Btcd.RiscV.storeLE k heap (a + o) v) := by
  have eq : a + o = a + q + (o - q) := by
    rw [BitVec.add_assoc, BitVec.add_comm q, BitVec.sub_add_cancel]
  rw [eq]
  exact h.trans (.store (List.mem_cons_of_mem _ List.mem_cons_self) fit
    (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) heap v)

/-- These registers contain the local variables. -/
theorem EvalHold.same {E : EvalCall} {r t : Nat → Word} (h : EvalHold E r)
    (same : ∀ j ∈ 2 :: saved, t j = r j) : EvalHold E t :=
  h.keep fun j mem => same j (by revert j; decide)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap i q loop skip : Nat} {last : List UInt8} {rows : List StackRow}
  {vs : List Spare} {vals : List (Nat × Word)} {u : State} {post : State → Prop}

/-- One step of the loop. -/
theorem Loaded.move (code : MoveCode (24 * q) loop skip)
    (even : (evalEntry + BitVec.ofNat 64 skip).toNat % 2 = 0)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Loaded H S base start E mine k u.mem n old room last out cap rows vs [])
    (pos : 0 < q) (le : i + q < rows.length) (site : Reach E loop vals u)
    (held : ∀ v ∈ vals, v.1 ∈ saved) (at_ : (8, out + word (24 * (i + q))) ∈ vals)
    (next : ∀ v, Loaded H S base start E mine k v.mem n old room last out cap
        ((rows.set i rows[i + q]).set (i + q) noRow) vs [] → Reach E skip vals v →
      Served p lib post v) : Served p lib post u := by
  have body := h.stage.body fixed
  have fits := h.stage.stack.fits
  have ha := h.stage.headers (i := i) (by omega)
  have hb := h.stage.headers le
  have kept := h.stage.holds rows[i] (List.getElem_mem _)
  have place : out + word (24 * (i + q)) = out + word (24 * i) + word (24 * q) := by
    rw [Nat.mul_add, ← X86.Counts.add, BitVec.add_assoc]
  have R := body.read i (q + 1) (by omega) (by omega)
  have W := body.write i (q + 1) (by omega) (by omega)
  rw [show 24 * (q + 1) = 24 * q + 24 by omega] at R W
  have r8 := site.2 _ at_
  rw [place] at hb r8
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨⟨pcE, hold⟩, regs⟩ := site
  dsimp only at *
  subst pcE
  obtain ⟨v, path, keep, new, clear, same, rest⟩ := code body.linked body.room R W (body.even i) r8
    ha.1 ha.2.2 hb.1 hb.2.1 hb.2.2
  refine .code path ?_
  have holdV := hold.same same
  have regsV : Regs vals v.regs := fun w mem =>
    (same w.1 (List.mem_cons_of_mem _ (held w mem))).trans (regs w mem)
  rw [← place] at keep clear
  have moved := h.shift (os := []) fixed (by omega) le keep (by simp) (by simp) (by simp) new
    (by simpa [HeaderOf, word] using clear)
  by_cases none : rows[i].ptr = 0#64
  · rw [ite_eq_left none] at rest
    have free : rows[i].blocks = [] := by
      simp [StackRow.blocks, scriptBlocks, kept.null.mpr none]
    rw [free] at moved
    exact next v moved ⟨⟨rest, holdV⟩, regsV⟩
  · rw [ite_eq_right none] at rest
    obtain ⟨pcV, link, block, count⟩ := rest
    have some : rows[i].cap ≠ 0 := fun eq => none (kept.null.mp eq)
    have small := kept.small
    rw [StackRow.blocks, blocks_some some] at moved
    exact moved.destroy fixed ⟨pcV, rfl, link, holdV.all.1, fun _ _ => rfl⟩ even block count
      (by omega) fun z siteZ _ last =>
        next z last ⟨⟨siteZ.pc, holdV.back siteZ⟩, regsV.back siteZ held⟩

end BtcLean.Impl.ISA.RV64.CoreEval
