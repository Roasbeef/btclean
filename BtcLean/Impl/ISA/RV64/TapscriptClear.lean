import BtcLean.Impl.ISA.RV64.ReadyCall
import BtcLean.Impl.ISA.RV64.TaprootBuild

/-!
  # The result area of the tapscript verifier constructor on RV64

  newBaseTapscriptSigVerifier returns a record of 288 bytes in the frame of its
  caller. The compiler clears this area at the entry and again before each
  return with a loop of four rounds. All loops use the same registers.

  Checked claims:
  * Each loop ends after four rounds and changes only the result area.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The address of newBaseTapscriptSigVerifier. -/
abbrev maker : Word := btcdRV64NewBaseTapscriptSigVerifierBase

/-- The code of the constructor. -/
abbrev makerText : Word × Array (BitVec 8) := (maker, btcdRV64NewBaseTapscriptSigVerifier)

/-- The parts of the stack that the constructor may change. -/
def makerArea : List (Nat × Nat) := [(0, 136), (144, 344)]

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link vm x y a base : Word}
  {depth cost off n k top : Nat} {I : Word → Prop} {start first : Memory} {s : State} {l : Fields}
  {area : List (Nat × Nat)} {code : Array (BitVec 8)} {post : State → Prop}

/-- The state of the constructor at one program counter. -/
abbrev InMaker := ReadyIn 488 makerArea

/-- A store to the frame through a computed address. -/
theorem putAt {pc w : Word} {r : Nat → Word} {m : Memory}
    (h : GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area l cost m)
    (linked : Linked p I start (base, code)) (off : Nat) (at_ : a = sp + word off)
    (avoid : Avoid l [(off, 8)] top) (fits : Within [(off, 8)] area) (slot : Slot top (word off) 8)
    (run : ∀ q, GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area
      ((off, 8, w) :: l) cost q → Text.Mapped base code q → CheckedArrives p ⟨pc, r, q⟩ post)
    (inner : off + 8 ≤ top := by decide) :
    DataAccess p.writable a 8 ∧ CheckedArrives p ⟨pc, r, storeLE 8 m a w⟩ post := by
  subst at_
  exact put h linked off 8 avoid fits slot (fun _ => Scan.read_eight _ _ _) run inner

/-- One round of a loop. The register X5 holds the address, and X6 the end. -/
def ClearRound (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (l : Fields) (cost : Nat) (loop done : Word) (off n : Nat)
    (s : State) (t : State) : Prop :=
  InMaker p H sp g depth I start first (if n = 1 then done else loop) l cost t ∧
    t.regs 5 = sp + word (off + 64) ∧ t.regs 6 = sp + word 400 ∧
    ∀ k ∈ [10, 11, 12, 13, 14, 15, 16], t.regs k = s.regs k

/-- The addresses and counts of the four rounds. -/
abbrev Turn (off n : Nat) : Prop := (off, n) ∈ [(144, 4), (208, 3), (272, 2), (336, 1)]

/-- One store of a round clears 8 bytes at offset `o` of the frame. -/
macro "rv_clear_step " seat:ident text:ident ex:ident code:ident at_:ident o:num : tactic =>
  `(tactic|
    (rv_window $text $ex
     simp only [$at_:ident]
     refine putAt $seat $code $o (by simp only [word]; try bv_decide) (of_decide_eq_true rfl)
       (by decide) (by decide) fun _ $seat $text => ?_
     have $seat := ($seat).forget fun _ mem => List.mem_cons_of_mem _ mem))

/-- One round of a loop clears 64 bytes, moves the address and compares it. -/
local macro "clear_round " h:ident code:ident at_:ident last:ident o0:num o1:num o2:num o3:num
    o4:num o5:num o6:num o7:num : tactic =>
  `(tactic|
    (refine from_pc ($h).pc ?_
     have text := ($code).now ($h).locals.frame
     have ex := ($code).1
     have seat := ($h).locals
     dsimp only at text ex
     rv_clear_step seat text ex $code $at_ $o0
     rv_clear_step seat text ex $code $at_ $o1
     rv_clear_step seat text ex $code $at_ $o2
     rv_clear_step seat text ex $code $at_ $o3
     rv_clear_step seat text ex $code $at_ $o4
     rv_clear_step seat text ex $code $at_ $o5
     rv_clear_step seat text ex $code $at_ $o6
     rv_clear_step seat text ex $code $at_ $o7
     rv_window text ex
     simp only [$at_:ident, $last:ident]
     refine ⟨_, .refl, ⟨?_, ($h).stack, ($h).thread, seat⟩, by
         simp [Btcd.RiscV.put, word, BitVec.add_assoc], $last, fun k mem => by
         have ne := (by decide : ∀ k ∈ [10, 11, 12, 13, 14, 15, 16], k ≠ 5) k mem
         simp [Btcd.RiscV.put, ne]⟩))

/-- The branch at the end of a round that is not the last one. -/
local macro "again" : tactic =>
  `(tactic|
    (dsimp only
     rw [ite_eq_left (by simp only [word]; bv_decide)]
     decide))

/-- The branch at the end of the last round. -/
local macro "ends" : tactic =>
  `(tactic|
    (dsimp only
     rw [ite_eq_right (by simp only [word]; bv_decide)]
     decide))

/-- The words that survive the first loop. -/
abbrev early (link x y : Word) : Fields := [(456, 8, y), (432, 8, x), (0, 8, link)]

/-- The words that survive the loop before the copy of the record. -/
abbrev late (link vm : Word) : Fields := [(480, 8, vm), (0, 8, link)]

/-- One round of the first loop. -/
theorem clearEntry (code : Linked p I start makerText)
    (h : InMaker p H sp g depth I start first (maker + 70) (early link x y) cost s)
    (turn : Turn off n) (at_ : s.regs 5 = sp + word off) (last : s.regs 6 = sp + word 400) :
    CheckedArrives p s (ClearRound p H sp g depth I start first (early link x y) cost
      (maker + 70) (maker + 110) off n s) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at turn
  rcases turn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · clear_round h code at_ last 144 152 160 168 176 184 192 200
    again
  · clear_round h code at_ last 208 216 224 232 240 248 256 264
    again
  · clear_round h code at_ last 272 280 288 296 304 312 320 328
    again
  clear_round h code at_ last 336 344 352 360 368 376 384 392
  ends

/-- One round of the loop before the return with an error. -/
theorem clearError (code : Linked p I start makerText)
    (h : InMaker p H sp g depth I start first (maker + 198) [(0, 8, link)] cost s)
    (turn : Turn off n) (at_ : s.regs 5 = sp + word off) (last : s.regs 6 = sp + word 400) :
    CheckedArrives p s (ClearRound p H sp g depth I start first [(0, 8, link)] cost
      (maker + 198) (maker + 238) off n s) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at turn
  rcases turn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · clear_round h code at_ last 144 152 160 168 176 184 192 200
    again
  · clear_round h code at_ last 208 216 224 232 240 248 256 264
    again
  · clear_round h code at_ last 272 280 288 296 304 312 320 328
    again
  clear_round h code at_ last 336 344 352 360 368 376 384 392
  ends

/-- One round of the loop before the copy of the record. -/
theorem clearRecord (code : Linked p I start makerText)
    (h : InMaker p H sp g depth I start first (maker + 276) (late link vm) cost s)
    (turn : Turn off n) (at_ : s.regs 5 = sp + word off) (last : s.regs 6 = sp + word 400) :
    CheckedArrives p s (ClearRound p H sp g depth I start first (late link vm) cost
      (maker + 276) (maker + 316) off n s) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at turn
  rcases turn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · clear_round h code at_ last 144 152 160 168 176 184 192 200
    again
  · clear_round h code at_ last 208 216 224 232 240 248 256 264
    again
  · clear_round h code at_ last 272 280 288 296 304 312 320 328
    again
  clear_round h code at_ last 336 344 352 360 368 376 384 392
  ends

/-- A loop of this form ends after four rounds. -/
theorem rounds {loop done : Word}
    (step : ∀ t off n, Turn off n → InMaker p H sp g depth I start first loop l cost t →
      t.regs 5 = sp + word off → t.regs 6 = sp + word 400 →
      CheckedArrives p t (ClearRound p H sp g depth I start first l cost loop done off n t))
    (h : InMaker p H sp g depth I start first loop l cost s) (at_ : s.regs 5 = sp + word 144)
    (last : s.regs 6 = sp + word 400) :
    Served p lib (fun t => InMaker p H sp g depth I start first done l cost t ∧
      t.regs 5 = sp + word 400 ∧ ∀ k ∈ [10, 11, 12, 13, 14, 15, 16], t.regs k = s.regs k) s := by
  refine .block (step s 144 4 (by decide) h at_ last) fun t1 ⟨h1, a1, c1, k1⟩ => ?_
  refine .block (step t1 208 3 (by decide) h1 a1 c1) fun t2 ⟨h2, a2, c2, k2⟩ => ?_
  refine .block (step t2 272 2 (by decide) h2 a2 c2) fun t3 ⟨h3, a3, c3, k3⟩ => ?_
  refine .block (step t3 336 1 (by decide) h3 a3 c3) fun t4 ⟨h4, a4, _, k4⟩ => .done ⟨h4, a4, ?_⟩
  exact fun k mem => (k4 k mem).trans ((k3 k mem).trans ((k2 k mem).trans (k1 k mem)))

end BtcLean.Impl.ISA.RV64.Taproot
