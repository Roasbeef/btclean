import BtcLean.Impl.ISA.RV64.TaprootEntry
import BtcLean.Impl.ISA.RV64.TaprootOffers

/-!
  # The option loop of the btcd BIP341 signature hash on RV64

  The function calls each option of its caller with the options object.

  Checked claims:
  * After the loop the object holds the selection that the options make in
    their order, starting from no annex and no extension.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g q link list : Word}
  {depth e cost price j : Nat} {I : Word → Prop} {start : Memory} {s : State} {l : Fields}
  {post : State → Prop} {v : Args} {cs : Choices} {os : List (Word × Nat)} {x : Picked}

/-- The words of the frame during the loop. -/
abbrev looping (link : Word) (v : Args) (list q : Word) (cs : Choices) : Fields :=
  (88, 8, q) :: entered link v list (word cs.length)

/-- A store to the frame that also keeps the selection. -/
private theorem putChosen {pc w : Word} {r : Nat → Word} {m : Memory}
    (h : GoLocals writerAssert p H ⟨sp, depth, 280⟩ g I start start area l cost m)
    (chosen : Chosen p H ⟨sp, depth, 280⟩ I start os q x m)
    (code : Linked p I start (here, btcdRV64TaprootSignatureHash)) (off : Nat)
    (avoid : Avoid l [(off, 8)] 280) (fits : Within [(off, 8)] area) (slot : Slot 280 (word off) 8)
    (run : ∀ q', GoLocals writerAssert p H ⟨sp, depth, 280⟩ g I start start area
      ((off, 8, w) :: l) cost q' → Chosen p H ⟨sp, depth, 280⟩ I start os q x q' →
      Text.Mapped here btcdRV64TaprootSignatureHash q' → CheckedArrives p ⟨pc, r, q'⟩ post)
    (inner : off + 8 ≤ 280 := by decide) :
    DataAccess p.writable (sp + word off) 8 ∧
      CheckedArrives p ⟨pc, r, storeLE 8 m (sp + word off) w⟩ post := by
  have next := h.save (w := w) off 8 avoid fits inner (Scan.read_eight _ _ _)
  refine ⟨h.frame.grant slot, run _ next (chosen.kept h.frame (h.stored off 8 w inner)
    (fun y mem r one => ?_) fun r mem => (chosen.fresh r mem).1.parts (rs := [(off, 8)]) h.frame
    (by simpa using inner)) (code.now next.frame)⟩
  obtain rfl := List.mem_singleton.mp one
  exact h.frame.spare inner y mem

/-- The state after the test of the loop with counter `j`. -/
structure Round (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (l : Fields) (cost size : Nat) (list q : Word) (j : Nat)
    (os : List (Word × Nat)) (x : Picked) (s : State) : Prop where
  /-- The control state and the frame. -/
  ready : Ready p H sp g depth I start start (if j < size then here + 110 else here + 142) l cost s
  /-- The selection so far. -/
  chosen : Chosen p H ⟨sp, depth, 280⟩ I start os q x s.mem
  /-- The registers of the loop. -/
  regs : s.regs 5 = list + word (8 * j) ∧ s.regs 6 = word j ∧ s.regs 10 = q

/-- The signed comparison of the loop. -/
private theorem compare (few : cs.length < 2 ^ 62) (le : j ≤ cs.length) (a b : Word) :
    (if decide ((word j).toInt < (word cs.length).toInt) = true then a else b) =
      if j < cs.length then a else b := by
  have num (k : Nat) (lt : k < 2 ^ 63) : (word k).toInt = k := by
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [word, BitVec.toNat_ofNat]; omega), word,
      BitVec.toNat_ofNat]
    omega
  rw [num j (by omega), num cs.length (by omega)]
  by_cases lt : j < cs.length
  · rw [ite_eq_left (decide_eq_true (by omega)), ite_eq_left lt]
  rw [ite_eq_right (by rw [decide_eq_true_iff]; omega), ite_eq_right lt]

/-- The function saves the object and enters the loop. -/
private theorem begin (h : Ready p H sp g depth I start start (here + 100)
      (entered link v list (word cs.length)) cost s)
    (code : Linked p I start (here, btcdRV64TaprootSignatureHash)) (arg : s.regs 10 = q)
    (chosen : Chosen p H ⟨sp, depth, 280⟩ I start os q x s.mem) (few : cs.length < 2 ^ 62) :
    CheckedArrives p s fun u =>
      Round p H sp g depth I start (looping link v list q cs) cost cs.length
        list q 0 os x u := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [h.stack, arg]
  refine putChosen h.locals chosen code 88 (of_decide_eq_true rfl) (by decide) (by decide)
    fun q0 locals chosen text => ?_
  rv_window text ex
  have cell : readLE q0 (sp + 256) 8 = list := locals.holds (256, 8, _) (by field_mem)
  simp only [h.stack, cell]
  refine ⟨locals.frame.get (by change Slot 280 256 8; decide), ?_⟩
  rv_window text ex
  have size : readLE q0 (sp + 264) 8 = word cs.length := locals.holds (264, 8, _) (by field_mem)
  simp only [h.stack, size]
  rw [show (0 : Word) = word 0 from rfl, compare (j := 0) few (Nat.zero_le _)]
  exact ⟨locals.frame.get (by change Slot 280 264 8; decide), _, .refl,
    ⟨rfl, h.stack, h.thread, locals⟩, chosen, (BitVec.add_zero _).symm, rfl, arg⟩

/-- The words of the frame during the call of option `j`. -/
abbrev calling (link : Word) (v : Args) (list q : Word) (cs : Choices) (j : Nat) : Fields :=
  (176, 8, list + word (8 * j)) :: (80, 8, word j) :: looping link v list q cs

/-- The function calls the closure. -/
private theorem call (h : Ready p H sp g depth I start start (here + 110)
      (looping link v list q cs) cost s)
    (code : Linked p I start (here, btcdRV64TaprootSignatureHash))
    (chosen : Chosen p H ⟨sp, depth, 280⟩ I start os q x s.mem) (arg : s.regs 10 = q)
    (at_ : s.regs 5 = list + word (8 * j)) (count : s.regs 6 = word j)
    (offers : Offers p lib H e price I start list cs) (lt : j < cs.length) :
    CheckedArrives p s fun u =>
      Ready p H sp g depth I start start (readLE start cs[j].1 8) (calling link v list q cs j) cost
        u ∧ Chosen p H ⟨sp, depth, 280⟩ I start os q x u.mem ∧ u.regs 1 = here + 126 ∧
        u.regs 26 = cs[j].1 ∧ u.regs 10 = q := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [h.stack, count]
  refine putChosen h.locals chosen code 80 (of_decide_eq_true rfl) (by decide) (by decide)
    fun q0 locals chosen text => ?_
  rv_window text ex
  simp only [h.stack, at_]
  refine putChosen locals chosen code 176 (of_decide_eq_true rfl) (by decide) (by decide)
    fun q1 locals chosen text => ?_
  rv_window text ex
  have cell := field offers.table offers.aligned (8 * j) 8 (by omega) (.inr rfl) (by omega)
  have serves := offers.serves cs[j] (List.getElem_mem lt)
  have frame := locals.frame
  simp only [at_]
  rw [show readLE q1 (list + word (8 * j)) 8 = _ from frame.read cell.2, offers.entry j lt,
    show readLE q1 cs[j].1 8 = _ from frame.read serves.closure.2.2]
  exact ⟨cell.1, ⟨serves.closure.1, serves.closure.2.1⟩, _, .refl,
    ⟨serves.even, h.stack, h.thread, locals⟩, chosen, rfl, rfl, arg⟩

/-- After the call the function goes to the next option. -/
private theorem advance (h : Ready p H sp g depth I start start (here + 126)
      (calling link v list q cs j) cost s)
    (code : Linked p I start (here, btcdRV64TaprootSignatureHash))
    (chosen : Chosen p H ⟨sp, depth, 280⟩ I start os q x s.mem) (few : cs.length < 2 ^ 62)
    (lt : j < cs.length) :
    CheckedArrives p s fun u =>
      Round p H sp g depth I start (looping link v list q cs) cost cs.length
        list q (j + 1) os x u := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a : readLE s.mem (sp + 176) 8 = list + word (8 * j) := h.know (176, 8, _) (by field_mem)
  have b : readLE s.mem (sp + 80) 8 = word j := h.know (80, 8, _) (by field_mem)
  have c : readLE s.mem (sp + 88) 8 = q := h.know (88, 8, _) (by field_mem)
  have d : readLE s.mem (sp + 264) 8 = word cs.length := h.know (264, 8, _) (by field_mem)
  have one : word j + 1 = word (j + 1) := (BitVec.ofNat_add j 1).symm
  rv_window text ex
  simp only [h.stack, a, b, c, d, one]
  rw [compare few lt]
  refine ⟨h.get (by decide), h.get (by decide), h.get (by decide), h.get (by decide), _, .refl,
    ⟨rfl, h.stack, h.thread, h.locals.forget fun _ mem => .tail _ (.tail _ mem)⟩, chosen, ?_, rfl,
    rfl⟩
  dsimp only
  rw [show (8 : Word) = word 8 from rfl, BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
  rfl

/-- The remaining options change the selection one after another. -/
private theorem rest (code : Linked p I start (here, btcdRV64TaprootSignatureHash))
    (offers : Offers p lib H e price I start list cs) (few : cs.length < 2 ^ 62) (deep : e ≤ depth)
    (next : ∀ t os, Ready p H sp g depth I start start (here + 142) (looping link v list q cs)
      (cost + price * cs.length) t → Chosen p H ⟨sp, depth, 280⟩ I start os q (picked cs) t.mem →
      Served p lib post t) (room : cost + price * cs.length ≤ H.room start) :
    ∀ (k j : Nat) (os : List (Word × Nat)) (s : State), j + k = cs.length →
      Round p H sp g depth I start (looping link v list q cs) (cost + price * j) cs.length list q j
        os (picked (cs.take j)) s → Served p lib post s := by
  intro k
  induction k with
  | zero =>
    intro j os s all h
    have ready := h.ready
    rw [ite_eq_right (by omega), show j = cs.length by omega] at ready
    have chosen := h.chosen
    rw [show j = cs.length by omega, List.take_length] at chosen
    exact next s os ready chosen
  | succ k ih =>
    intro j os s all h
    have lt : j < cs.length := by omega
    have ready := h.ready
    rw [ite_eq_left lt] at ready
    refine .block (call ready code h.chosen h.regs.2.2 h.regs.1 h.regs.2.1 offers lt)
      fun t ⟨ht, chosen, t1, t26, t10⟩ => ?_
    have more : price * j + price ≤ price * cs.length := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ lt
    have grown := ht.locals.effect.grown
    refine .bind ((offers.serves cs[j] (List.getElem_mem lt)).run ⟨sp, depth, 280⟩ start os q _ t
      ht.pc t26 t10 (by rw [t1]; decide) ht.stack deep (by decide : 24 ≤ 280)
      (by rw [ht.thread]; exact ht.locals.frame) ht.locals.cached chosen grown.live
      (by have := grown.room; omega)) fun u ⟨ret, os', picks, effect⟩ => ?_
    have hu : Ready p H sp g depth I start start (here + 126) (calling link v list q cs j)
        (cost + price * j + price) u :=
      ⟨ret.1.trans t1, ret.2.1.trans ht.stack, ret.2.2.trans ht.thread,
        ht.locals.step effect chosen.fresh (of_decide_eq_true rfl) (by decide)
          (by change ∀ r ∈ [(8, 16)], r.1 + r.2 ≤ 280; decide)⟩
    refine RV64.Served.block (advance hu code picks few lt) fun w hw =>
      ih (j + 1) os' w (by omega) ?_
    rw [Nat.mul_succ, ← Nat.add_assoc]
    have grow : cs[j].2 (picked (cs.take j)) = picked (cs.take (j + 1)) := by
      rw [List.take_succ_eq_append_getElem lt, picked, picked, List.foldl_append]
      rfl
    rwa [grow] at hw

/-- The function applies all options to the new object. -/
theorem options (h : Ready p H sp g depth I start start (here + 100)
      (entered link v list (word cs.length)) cost s)
    (code : Linked p I start (here, btcdRV64TaprootSignatureHash)) (arg : s.regs 10 = q)
    (chosen : Chosen p H ⟨sp, depth, 280⟩ I start os q (none, none) s.mem)
    (offers : Offers p lib H e price I start list cs) (deep : e ≤ depth)
    (room : cost + price * cs.length ≤ H.room start)
    (next : ∀ t os, Ready p H sp g depth I start start (here + 142) (saved link q v)
      (cost + price * cs.length) t → Chosen p H ⟨sp, depth, 280⟩ I start os q (picked cs) t.mem →
      Served p lib post t) : Served p lib post s := by
  have few : cs.length < 2 ^ 62 := by
    have small := offers.table.1
    omega
  refine .block (begin h code arg chosen few) fun t ht => ?_
  refine rest code offers few deep (fun t os ht picks => next t os ⟨ht.pc, ht.stack, ht.thread,
    ht.locals.forget fun f mem => ?_⟩ picks) room cs.length 0 os t (by omega) ht
  simp only [saved, looping, entered, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
  tauto

end BtcLean.Impl.ISA.RV64.Taproot
