import BtcLean.Impl.ISA.X86.TaprootEntry
import BtcLean.Impl.ISA.X86.TaprootOffers

/-!
  # The option loop of the btcd BIP341 signature hash on x86-64

  The function calls each option of its caller with the options object.

  Checked claims:
  * After the loop the object holds the selection that the options make in
    their order, starting from no annex and no extension.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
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
private theorem putChosen {pc w fs : Word} {r : Nat → Word} {f : Flags} {m : Memory}
    (user : Canonical p) (h : GoLocals writerAssert p H ⟨sp, depth, 272⟩ g I start start area l
      cost m)
    (chosen : Chosen p H ⟨sp, depth, 272⟩ I start os q x m)
    (code : Linked p I start (here, btcdAMD64TaprootSignatureHash)) (off : Nat)
    (avoid : Avoid l [(off, 8)] 272) (fits : Within [(off, 8)] area)
    (run : ∀ q', GoLocals writerAssert p H ⟨sp, depth, 272⟩ g I start start area
      ((off, 8, w) :: l) cost q' → Chosen p H ⟨sp, depth, 272⟩ I start os q x q' →
      Mapped here btcdAMD64TaprootSignatureHash q' → CheckedArrives p ⟨pc, r, f, q', fs⟩ post)
    (inner : off + 8 ≤ 272 := by decide) :
    UserSpan p.writable (sp + word off) 8 ∧
      CheckedArrives p ⟨pc, r, f, storeLE 8 m (sp + word off) w, fs⟩ post := by
  have next := h.save (w := w) off 8 avoid fits inner (Scan.read_eight _ _ _)
  refine ⟨user.write (h.frame.held.high h.frame.held.write inner), run _ next
    (chosen.kept h.frame (h.stored off 8 w inner)
    (fun y mem r one => ?_) fun r mem => (chosen.fresh r mem).1.parts (rs := [(off, 8)]) h.frame
    (by simpa using inner)) (code.now next.frame)⟩
  obtain rfl := List.mem_singleton.mp one
  exact h.frame.spare inner y mem

/-- The state after the test of the loop with counter `j`. -/
structure Round (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (l : Fields) (cost size : Nat) (q : Word) (j : Nat)
    (os : List (Word × Nat)) (x : Picked) (s : State) : Prop where
  /-- The control state and the frame. -/
  ready : Ready p H sp g depth I start start
    (Runs (if j < size then here + 95 else here + 143) sp g) l cost s
  /-- The selection so far. -/
  chosen : Chosen p H ⟨sp, depth, 272⟩ I start os q x s.mem
  /-- The registers of the loop. -/
  regs : s.regs 1 = word j ∧ s.regs 0 = q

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
private theorem begin (user : Canonical p)
    (h : Ready p H sp g depth I start start (Runs (here + 86) sp g)
      (entered link v list (word cs.length)) cost s)
    (code : Linked p I start (here, btcdAMD64TaprootSignatureHash)) (arg : s.regs 0 = q)
    (chosen : Chosen p H ⟨sp, depth, 272⟩ I start os q x s.mem) (few : cs.length < 2 ^ 62) :
    CheckedArrives p s fun u =>
      Round p H sp g depth I start (looping link v list q cs) cost cs.length q 0 os x u := by
  refine from_pc h.run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have run := h.run
  dsimp only at text ex
  x86_block text
  simp only [zeroAdd, run.stack, arg]
  refine putChosen user h.locals chosen code 88 (of_decide_eq_true rfl) (by decide)
    fun q0 locals chosen text => ?_
  x86_block text
  have size : readLE q0 (sp + 200) 8 = word cs.length := locals.holds (200, 8, _) (by field_mem)
  x86_block text
  simp only [zeroAdd, run.stack, size]
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = word 0 by decide,
    compare (j := 0) few (Nat.zero_le _)]
  exact ⟨h.get user (by decide), by dsimp only; split <;> decide, _, .refl,
    ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩, locals⟩, chosen, rfl, arg⟩

/-- The words of the frame during the call of option `j`. -/
abbrev calling (link : Word) (v : Args) (list q : Word) (cs : Choices) (j : Nat) : Fields :=
  (80, 8, word j) :: looping link v list q cs

/-- The function calls the closure. -/
private theorem call (user : Canonical p)
    (h : Ready p H sp g depth I start start (Runs (here + 95) sp g) (looping link v list q cs)
      cost s)
    (code : Linked p I start (here, btcdAMD64TaprootSignatureHash))
    (chosen : Chosen p H ⟨sp, depth, 272⟩ I start os q x s.mem) (arg : s.regs 0 = q)
    (count : s.regs 1 = word j) (deep : 8 ≤ depth)
    (offers : Offers p lib H e price I start list cs) (lt : j < cs.length) :
    CheckedArrives p s fun u =>
      Ready p H sp g depth I start start (Calls (readLE start cs[j].1 8) (here + 117) sp g)
        (calling link v list q cs j) cost u ∧
        Chosen p H ⟨sp, depth, 272⟩ I start os q x u.mem ∧ u.regs 2 = cs[j].1 ∧ u.regs 0 = q := by
  refine from_pc h.run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have run := h.run
  dsimp only at text ex
  x86_block text
  simp only [zeroAdd, run.stack, count]
  refine putChosen user h.locals chosen code 80 (of_decide_eq_true rfl) (by decide)
    fun q0 locals chosen text => ?_
  x86_block text
  have small := offers.table.1
  have shift : word j <<< 3 = word (8 * j) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Nat.shiftLeft_eq]
    omega
  have table : readLE q0 (sp + 192) 8 = list := locals.holds (192, 8, _) (by field_mem)
  have cell := field user offers.table (8 * j) 8 (by omega)
  have serves := offers.serves cs[j] (List.getElem_mem lt)
  have frame := locals.frame
  simp only [zeroAdd, addZero, run.stack, table, count, shift]
  rw [show readLE q0 (list + word (8 * j)) 8 = _ from frame.read cell.2, offers.entry j lt,
    show readLE q0 cs[j].1 8 = _ from frame.read serves.closure.2]
  have hidden := pushed (ret := here + 117) frame deep
  refine ⟨h.get user (by decide), cell.1, user.read serves.closure.1, below user frame deep,
    serves.canonical, _, .refl, ⟨.of (m := q0) ⟨⟨rfl, rfl, run.thread, run.low, run.high⟩,
      congrArg (storeLE _ _ _) (by decide)⟩ (by decide), by exact locals.called deep⟩, ?_, rfl, arg⟩
  exact chosen.kept frame hidden (fun _ _ _ no => by cases no) fun _ _ _ no => by cases no

/-- After the call the function goes to the next option. -/
private theorem advance (user : Canonical p)
    (h : Ready p H sp g depth I start start (Runs (here + 117) sp g) (calling link v list q cs j)
      cost s)
    (code : Linked p I start (here, btcdAMD64TaprootSignatureHash))
    (chosen : Chosen p H ⟨sp, depth, 272⟩ I start os q x s.mem) (few : cs.length < 2 ^ 62)
    (lt : j < cs.length) :
    CheckedArrives p s fun u =>
      Round p H sp g depth I start (looping link v list q cs) cost cs.length q (j + 1) os x u := by
  refine from_pc h.run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have run := h.run
  dsimp only at text ex
  have b : readLE s.mem (sp + 80) 8 = word j := h.know (80, 8, _) (by field_mem)
  have c : readLE s.mem (sp + 88) 8 = q := h.know (88, 8, _) (by field_mem)
  have d : readLE s.mem (sp + 200) 8 = word cs.length := h.know (200, 8, _) (by field_mem)
  have one : word j + 1 = word (j + 1) := (BitVec.ofNat_add j 1).symm
  x86_block text
  simp only [zeroAdd, run.stack, b, c, d, one]
  rw [compare few lt]
  exact ⟨h.get user (by decide), h.get user (by decide), h.get user (by decide),
    by dsimp only; split <;> decide, _, .refl,
    ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩, h.locals.forget fun _ mem => .tail _ mem⟩,
    chosen, rfl, rfl⟩

/-- The remaining options change the selection one after another. -/
private theorem rest (user : Canonical p) (code : Linked p I start
    (here, btcdAMD64TaprootSignatureHash))
    (offers : Offers p lib H e price I start list cs) (few : cs.length < 2 ^ 62)
      (deep : 8 + e ≤ depth)
    (next : ∀ t os, Ready p H sp g depth I start start (Runs (here + 143) sp g)
      (looping link v list q cs) (cost + price * cs.length) t → Chosen p H ⟨sp, depth, 272⟩ I start
        os q (picked cs) t.mem →
      Served p lib post t) (room : cost + price * cs.length ≤ H.room start) :
    ∀ (k j : Nat) (os : List (Word × Nat)) (s : State), j + k = cs.length →
      Round p H sp g depth I start (looping link v list q cs) (cost + price * j) cs.length q j os
        (picked (cs.take j)) s → Served p lib post s := by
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
    refine .block (call user ready code h.chosen h.regs.2 h.regs.1 (by omega) offers lt)
      fun t ⟨ht, chosen, t2, t0⟩ => ?_
    have more : price * j + price ≤ price * cs.length := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ lt
    have grown := ht.locals.effect.grown
    refine .bind ((offers.serves cs[j] (List.getElem_mem lt)).run ⟨sp, depth, 272⟩ start os q _ g _
      t
      ht.run t2 t0 deep (by decide : 16 ≤ 272) ht.locals.frame ht.locals.cached chosen grown.live
      (by have := grown.room; omega)) fun u ⟨ret, os', picks, effect⟩ => ?_
    have hu : Ready p H sp g depth I start start (Runs (here + 117) sp g)
        (calling link v list q cs j) (cost + price * j + price) u :=
      ⟨ret, ht.locals.step effect chosen.fresh (of_decide_eq_true rfl) (by decide)
          (by change ∀ r ∈ [(0, 16)], r.1 + r.2 ≤ 272; decide)⟩
    refine X86.Served.block (advance user hu code picks few lt) fun w hw =>
      ih (j + 1) os' w (by omega) ?_
    rw [Nat.mul_succ, ← Nat.add_assoc]
    have grow : cs[j].2 (picked (cs.take j)) = picked (cs.take (j + 1)) := by
      rw [List.take_succ_eq_append_getElem lt, picked, picked, List.foldl_append]
      rfl
    rwa [grow] at hw

/-- The function applies all options to the new object. -/
theorem options (user : Canonical p) (h : Ready p H sp g depth I start start (Runs (here + 86) sp g)
      (entered link v list (word cs.length)) cost s)
    (code : Linked p I start (here, btcdAMD64TaprootSignatureHash)) (arg : s.regs 0 = q)
    (chosen : Chosen p H ⟨sp, depth, 272⟩ I start os q (none, none) s.mem)
    (offers : Offers p lib H e price I start list cs) (deep : 8 + e ≤ depth)
    (room : cost + price * cs.length ≤ H.room start)
    (next : ∀ t os, Ready p H sp g depth I start start (Runs (here + 143) sp g) (saved link q v)
      (cost + price * cs.length) t → Chosen p H ⟨sp, depth, 272⟩ I start os q (picked cs) t.mem →
      Served p lib post t) : Served p lib post s := by
  have few : cs.length < 2 ^ 62 := by
    have small := offers.table.1
    omega
  refine .block (begin user h code arg chosen few) fun t ht => ?_
  refine rest user code offers few deep (fun t os ht picks => next t os ⟨ht.run,
    ht.locals.forget fun f mem => ?_⟩ picks) room cs.length 0 os t (by omega) ht
  simp only [saved, looping, entered, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
  tauto

end BtcLean.Impl.ISA.X86.Taproot
