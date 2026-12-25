import BtcLean.Impl.ISA.FinalTokenPlace
import BtcLean.Impl.ISA.RV64.BuildWitnessNested
import BtcLean.Impl.ISA.RV64.BuildWitnessNestedCode
import BtcLean.Impl.ISA.RV64.ProgramFound

/-!
# btcd's buildWitnessProgram asks for the push of a nested program on RV64

Checked claims:

* `Redeem.high`: the words that the function keeps for the redeem script survive its
  calls.
* `At.asks`: the function finds the witness program in the redeem script and calls
  `canonicalDataPushScript` on it.
-/

namespace BtcLean.Impl.ISA.RV64.BuildWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.FinalToken (Slice)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {sp vm ptr cap ra g bit q len c : Word}
  {sig program : List UInt8} {ver : Nat} {s : State} {t : Script.Token}

/-- The words that the function keeps for the redeem script at `q`. -/
def Redeem (m : Memory) (sp q len c : Word) : Prop :=
  readLE m (sp + 56) 8 = q ∧ readLE m (sp + 40) 8 = len ∧ readLE m (sp + 48) 8 = c

/-- They are in the upper part of the frame. -/
theorem Redeem.high (h : Redeem m sp q len c) (same : High sp m heap) : Redeem heap sp q len c :=
  ⟨(same.2 _ _ (by decide) (by decide)).trans h.1,
    (same.2 _ _ (by decide) (by decide)).trans h.2.1,
    (same.2 _ _ (by decide) (by decide)).trans h.2.2⟩

/-- If the last push is a witness program, the function calls `canonicalDataPushScript`
on it. -/
theorem At.asks (h : At (btcdRV64BuildWitnessProgramBase + 244) m sp vm ptr cap ra g bit sig s)
    (slice : Slice ptr sig t (s.regs 10) (s.regs 11) (s.regs 12))
    (found : Script.witnessProgram? t.data = some (ver, program))
    (code : Methods p m) (access : RedeemAccess p m sp g ptr cap sig) :
    CheckedArrives p s (fun u =>
      u.pc = btcdRV64CanonicalDataPushBase ∧ u.regs 1 = btcdRV64BuildWitnessProgramBase + 298 ∧
      u.regs 2 = sp ∧ u.regs 27 = g ∧ u.regs 10 = s.regs 10 ∧ u.regs 11 = word t.data.length ∧
      Framed m u.mem (lowest sp) 416 ∧ Kept u.mem sp vm ptr (word sig.length) cap ra bit ∧
      Redeem u.mem sp (s.regs 10) (word t.data.length) (s.regs 12)) := by
  have few := Program.size found
  obtain ⟨pc, ⟨top, thread⟩, framed, kept⟩ := h
  obtain ⟨_, r, heap⟩ := s
  dsimp only at pc top thread framed kept slice ⊢
  subst pc
  obtain ⟨size, -, -, place⟩ := slice
  obtain ⟨k, start, inside, bytes⟩ := place fun none => by
    rw [none] at few
    exact absurd few.1 (by decide)
  have now := code.after access.write (low_framed framed)
  have write := RedeemAccess.own access.write
  have read := RedeemAccess.own access.read
  have aligned := lined access.aligned
  have away := FinalData.textAway write now.1.2.2
  have held := heldData_framed heap sp (r 10) (r 11) (r 12)
  have link := heldData_link heap sp (r 10) (r 11) (r 12)
  have some' : r 11 ≠ 0 := by
    rw [size]
    intro zero
    have := congrArg BitVec.toNat zero
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    change t.data.length = 0 at this
    omega
  obtain ⟨⟨_, rs, mem⟩, one, rfl, back, top', g', a0, a1, -, same⟩ :=
    testData now.1.1 now.1.2 away write aligned top some'
  dsimp only at back top' g' a0 a1 same
  subst mem
  have pushed := fun a n away => (held a n away).trans (framed a n away)
  have env := access.after (low_framed pushed)
  have now' := code.after access.write (low_framed pushed)
  have redeem : Redeem (heldData heap sp (r 10) (r 11) (r 12)) sp (r 10)
      (word t.data.length) (r 12) := by
    rw [← size]
    simp (disch := decide) only [Redeem, heldData, DisjointRead.read_field, Scan.read_eight,
      and_self]
  have cell : DisjointRead (sp + 8) 8 (r 10) t.data.length := by
    have := (access.tables.1.storeField 360 8 (by decide)).field k t.data.length inside
    rwa [show lowest sp + BitVec.ofNat 64 360 = sp + 8 by
      conv_rhs => rw [← (lowest_at sp).1]
      rw [BitVec.add_assoc]; rfl, ← word, ← start] at this
  obtain ⟨_, u, two, _, step, pc', rsp, g₂, yes, mem⟩ :=
    Program.isProgram (r := rs) (bytes := t.data) (data := r 10) now'.2.1 now'.2.2
      ((FinalData.textAway write now'.2.2.2).storeField 8 8 (by decide))
      (Spend.rvSlot write aligned (by decide) (by decide) (by decide)) top'
      (by rw [back]; decide +kernel) a0 (a1.trans size)
      (by rw [start]; exact access.script.field k _ inside) cell
      (by
        intro i hi
        have at_ := env.contents (k + i) (by omega)
        have same : t.data[i] = sig[k + i] := by
          rw [List.getElem_of_eq bytes, List.getElem_take, List.getElem_drop]
        rw [same, ← at_]
        refine congrArg _ ?_
        rw [start, BitVec.add_assoc, word, word, word, BitVec.ofNat_add]) found
  have after : Framed heap u.mem (lowest sp) 416 := by
    rw [mem]
    exact fun a n away => (slot_framed (by decide) a n away).trans (held a n away)
  have high : High sp (heldData heap sp (r 10) (r 11) (r 12)) u.mem := by
    rw [mem]
    exact High.store (by decide)
  obtain ⟨_, u, heap'⟩ := u
  dsimp only at pc' rsp g₂ yes mem after high
  rw [back] at pc'
  subst pc'
  have now₂ := now.after access.write (low_framed after)
  have redeem₂ := redeem.high high
  obtain ⟨v, three, pc₃, link₃, rsp₃, g₃, x0, x1, -, mem₃⟩ :=
    callCanonical now₂.1.1 now₂.1.2 read aligned rsp yes redeem₂.1 redeem₂.2.1 redeem₂.2.2
  refine ⟨v, one.trans ((two.tail step).trans three), pc₃, link₃, rsp₃,
    g₃.trans (g₂.trans (g'.trans thread)), x0, x1, ?_, ?_, ?_⟩
  · rw [mem₃]
    exact fun a n away => (after a n away).trans (framed a n away)
  · rw [mem₃]
    exact kept.after after (high.1.trans link)
  · rwa [mem₃]

end BtcLean.Impl.ISA.RV64.BuildWitness
